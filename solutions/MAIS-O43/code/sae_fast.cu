// *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
#include <cuda_runtime.h>
#include <cuda_fp16.h>
#include <stdint.h>
#include <math.h>
#include <stdio.h>

constexpr int N_DIM = 64;
constexpr float GRAD_SCALE = 64.0f;

__device__ __forceinline__ uint32_t smem_u32addr(const void* ptr) {
    return static_cast<uint32_t>(__cvta_generic_to_shared(ptr));
}
__device__ __forceinline__ void cp_async_16(void* smem_ptr, const void* gmem_ptr) {
    uint32_t dst = smem_u32addr(smem_ptr);
    asm volatile("cp.async.ca.shared.global [%0], [%1], 16;\n" :: "r"(dst), "l"(gmem_ptr));
}
__device__ __forceinline__ void cp_async_commit() { asm volatile("cp.async.commit_group;\n" ::); }
template <int N_WAIT>
__device__ __forceinline__ void cp_async_wait() { asm volatile("cp.async.wait_group %0;\n" :: "n"(N_WAIT)); }

__device__ __forceinline__ void ldmatrix_x4(
    uint32_t& r0, uint32_t& r1, uint32_t& r2, uint32_t& r3, const void* ptr
) {
    uint32_t addr = smem_u32addr(ptr);
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.shared.b16 {%0, %1, %2, %3}, [%4];\n"
        : "=r"(r0), "=r"(r1), "=r"(r2), "=r"(r3) : "r"(addr));
}
__device__ __forceinline__ void ldmatrix_x4_trans(
    uint32_t& r0, uint32_t& r1, uint32_t& r2, uint32_t& r3, const void* ptr
) {
    uint32_t addr = smem_u32addr(ptr);
    asm volatile("ldmatrix.sync.aligned.m8n8.x4.trans.shared.b16 {%0, %1, %2, %3}, [%4];\n"
        : "=r"(r0), "=r"(r1), "=r"(r2), "=r"(r3) : "r"(addr));
}
__device__ __forceinline__ void mma_m16n8k16(
    float& d0, float& d1, float& d2, float& d3,
    uint32_t a0, uint32_t a1, uint32_t a2, uint32_t a3,
    uint32_t b0, uint32_t b1
) {
    asm volatile(
        "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32 "
        "{%0, %1, %2, %3}, {%4, %5, %6, %7}, {%8, %9}, {%0, %1, %2, %3};\n"
        : "+f"(d0), "+f"(d1), "+f"(d2), "+f"(d3)
        : "r"(a0), "r"(a1), "r"(a2), "r"(a3), "r"(b0), "r"(b1));
}

__device__ __forceinline__ void load_A_rm(
    uint32_t& a0, uint32_t& a1, uint32_t& a2, uint32_t& a3,
    const __half* S, int row0, int col0, int ld, int lane
) {
    int r = row0 + (lane & 15);
    int c = col0 + ((lane >> 4) << 3);
    ldmatrix_x4(a0, a1, a2, a3, &S[r * ld + c]);
}
__device__ __forceinline__ void load_A_tr(
    uint32_t& a0, uint32_t& a1, uint32_t& a2, uint32_t& a3,
    const __half* S, int k0, int m0, int ld, int lane
) {
    int k = k0 + (lane & 7) + ((lane >> 4) << 3);
    int m = m0 + (((lane >> 3) & 1) << 3);
    ldmatrix_x4_trans(a0, a1, a2, a3, &S[k * ld + m]);
}
__device__ __forceinline__ void load_B2_rm(
    uint32_t& b0_0, uint32_t& b1_0, uint32_t& b0_1, uint32_t& b1_1,
    const __half* S, int k0, int n0, int ld, int lane
) {
    int k = k0 + (lane & 15);
    int n = n0 + ((lane >> 4) << 3);
    ldmatrix_x4_trans(b0_0, b1_0, b0_1, b1_1, &S[k * ld + n]);
}
__device__ __forceinline__ void load_B2_tr(
    uint32_t& b0_0, uint32_t& b1_0, uint32_t& b0_1, uint32_t& b1_1,
    const __half* S, int n0, int k0, int ld, int lane
) {
    int n = n0 + (lane & 7) + ((lane >> 4) << 3);
    int k = k0 + (((lane >> 3) & 1) << 3);
    ldmatrix_x4(b0_0, b1_0, b0_1, b1_1, &S[n * ld + k]);
}

template <int ROWS, int COLS, int LD>
__device__ __forceinline__ void async_load_tile(
    __half* __restrict__ smem, const __half* __restrict__ gmem, int g_ld, int tid
) {
    constexpr int VEC_PER_ROW = COLS / 8;
    constexpr int TOTAL = ROWS * VEC_PER_ROW;
    #pragma unroll
    for (int i = tid; i < TOTAL; i += 256) {
        int r = i / VEC_PER_ROW;
        int c = (i % VEC_PER_ROW) * 8;
        cp_async_16(&smem[r * LD + c], &gmem[r * g_ld + c]);
    }
}
template <int ROWS, int COLS, int LD>
__device__ __forceinline__ void sync_load_tile(
    __half* __restrict__ smem, const __half* __restrict__ gmem, int g_ld, int tid
) {
    constexpr int VEC_PER_ROW = COLS / 8;
    constexpr int TOTAL = ROWS * VEC_PER_ROW;
    #pragma unroll
    for (int i = tid; i < TOTAL; i += 256) {
        int r = i / VEC_PER_ROW;
        int c = (i % VEC_PER_ROW) * 8;
        *reinterpret_cast<int4*>(&smem[r * LD + c]) = *reinterpret_cast<const int4*>(&gmem[r * g_ld + c]);
    }
}

// ============================================================================
// SINGLE-PASS FUSED KERNEL FOR M = 128 (BT = 128!) AND M = 256 (BT = 64)
// 5 GEMMs, ZERO R_chunk!
// M=128, BT=128: 126 KB SMEM -> 1 block/SM, 2x better A/B reuse, 2x fewer syncs!
// M=256, BT=64:  133 KB SMEM -> 1 block/SM!
// ============================================================================
template <int M_VAL, int BT>
__global__ void __launch_bounds__(256, 1) fused_1pass_kernel(
    const __half* __restrict__ Y_h,
    const __half* __restrict__ W_h,
    const __half* __restrict__ D_h,
    const float* __restrict__ b_f,
    const float* __restrict__ lam_f,
    float* __restrict__ gW,
    float* __restrict__ gD,
    float* __restrict__ gb,
    float* __restrict__ loss_mse,
    float* __restrict__ loss_l1,
    int b_start, int batch_size
) {
    constexpr int LD_64 = 72;
    constexpr int LD_M = M_VAL + 8;
    constexpr int WM_ROWS = BT / 2;             // 64 for BT=128, 32 for BT=64
    constexpr int WM_M16 = WM_ROWS / 16;        // 4 for BT=128, 2 for BT=64
    constexpr int WM_COLS = M_VAL / 4;          // 32 for M=128, 64 for M=256
    constexpr int N8_PER_WARP = WM_COLS / 8;    // 4 for M=128, 8 for M=256
    constexpr int N16_PER_WARP = WM_COLS / 16;  // 2 for M=128, 4 for M=256
    constexpr int YHAT_M16 = BT / 64;           // 2 for BT=128 (32 rows/warp), 1 for BT=64 (16 rows/warp)
    constexpr int GD_M16 = M_VAL / 64;          // 2 for M=128, 4 for M=256

    extern __shared__ char smem_raw[];
    __half* sW = reinterpret_cast<__half*>(smem_raw);
    __half* sD = sW + N_DIM * LD_M;
    __half* sY0 = sD + M_VAL * LD_64;
    __half* sY1 = sY0 + BT * LD_64;
    __half* sC = sY1 + BT * LD_64;
    __half* sR = sC + BT * LD_M;
    float* sb = reinterpret_cast<float*>(sR + BT * LD_64);

    const int k = blockIdx.y;
    const int slice_id = blockIdx.x;
    const int num_slices = gridDim.x;
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    const int g_id = lane >> 2;
    const int t_in_g = lane & 3;

    const int wa_r = (warp_id >> 2) * WM_ROWS;
    const int wa_c = (warp_id & 3) * WM_COLS;
    const int wa_gw_r = (warp_id >> 2) * 32;
    const int wb_r_yhat = (warp_id >> 1) * (BT / 4);
    const int wb_r_gd = (warp_id >> 1) * (M_VAL / 4);
    const int wb_c = (warp_id & 1) * 32;

    const __half* W_k = W_h + (size_t)k * N_DIM * M_VAL;
    const __half* D_k = D_h + (size_t)k * M_VAL * N_DIM;
    const float* b_k = b_f + (size_t)k * M_VAL;
    const float lam_scaled = lam_f[k] * GRAD_SCALE;

    sync_load_tile<N_DIM, M_VAL, LD_M>(sW, W_k, M_VAL, tid);
    sync_load_tile<M_VAL, N_DIM, LD_64>(sD, D_k, N_DIM, tid);
    if (tid < M_VAL) sb[tid] = b_k[tid];

    const int total_tiles = batch_size / BT;
    const int t_begin = (slice_id * total_tiles) / num_slices;
    const int t_end = ((slice_id + 1) * total_tiles) / num_slices;

    if (t_begin < t_end) {
        async_load_tile<BT, N_DIM, LD_64>(sY0, Y_h + (size_t)(b_start + t_begin * BT) * N_DIM, N_DIM, tid);
        cp_async_commit();
    }

    float gd_acc[GD_M16][4][4];
    float gw_acc[2][N8_PER_WARP][4];
    float gb_acc[N8_PER_WARP][2];
    #pragma unroll
    for (int i = 0; i < GD_M16; ++i)
        #pragma unroll
        for (int j = 0; j < 4; ++j)
            gd_acc[i][j][0] = gd_acc[i][j][1] = gd_acc[i][j][2] = gd_acc[i][j][3] = 0.0f;
    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < N8_PER_WARP; ++j)
            gw_acc[i][j][0] = gw_acc[i][j][1] = gw_acc[i][j][2] = gw_acc[i][j][3] = 0.0f;
    #pragma unroll
    for (int j = 0; j < N8_PER_WARP; ++j)
        gb_acc[j][0] = gb_acc[j][1] = 0.0f;

    __syncthreads();
    float b_reg[N8_PER_WARP][2];
    #pragma unroll
    for (int j = 0; j < N8_PER_WARP; ++j) {
        int c0 = wa_c + j * 8 + 2 * t_in_g;
        b_reg[j][0] = sb[c0];
        b_reg[j][1] = sb[c0 + 1];
    }

    float local_mse = 0.0f, local_l1 = 0.0f;
    int buf = 0;

    for (int t = t_begin; t < t_end; ++t) {
        cp_async_wait<0>();
        __syncthreads();
        __half* sY = (buf == 0) ? sY0 : sY1;
        __half* sY_next = (buf == 0) ? sY1 : sY0;
        if (t + 1 < t_end) {
            async_load_tile<BT, N_DIM, LD_64>(sY_next, Y_h + (size_t)(b_start + (t + 1) * BT) * N_DIM, N_DIM, tid);
            cp_async_commit();
        }

        // GEMM 1: C[BT, M] = ReLU(Y[BT, 64] @ W[64, M] + b)
        float c_acc[WM_M16][N8_PER_WARP][4];
        #pragma unroll
        for (int i = 0; i < WM_M16; ++i)
            #pragma unroll
            for (int j = 0; j < N8_PER_WARP; ++j)
                c_acc[i][j][0] = c_acc[i][j][1] = c_acc[i][j][2] = c_acc[i][j][3] = 0.0f;

        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += 16) {
            uint32_t a[WM_M16][4];
            #pragma unroll
            for (int i = 0; i < WM_M16; ++i)
                load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sY, wa_r + i * 16, kk, LD_64, lane);
            #pragma unroll
            for (int j2 = 0; j2 < N16_PER_WARP; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sW, kk, wa_c + j2 * 16, LD_M, lane);
                #pragma unroll
                for (int i = 0; i < WM_M16; ++i) {
                    mma_m16n8k16(c_acc[i][2*j2][0], c_acc[i][2*j2][1], c_acc[i][2*j2][2], c_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(c_acc[i][2*j2+1][0], c_acc[i][2*j2+1][1], c_acc[i][2*j2+1][2], c_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }

        uint32_t mask0 = 0u, mask1 = 0u;
        #pragma unroll
        for (int i = 0; i < WM_M16; ++i) {
            int r0 = wa_r + i * 16 + g_id;
            int r1 = r0 + 8;
            #pragma unroll
            for (int j = 0; j < N8_PER_WARP; ++j) {
                int col = wa_c + j * 8 + 2 * t_in_g;
                float v0 = c_acc[i][j][0] + b_reg[j][0];
                float v1 = c_acc[i][j][1] + b_reg[j][1];
                float v2 = c_acc[i][j][2] + b_reg[j][0];
                float v3 = c_acc[i][j][3] + b_reg[j][1];
                int bb = (i * N8_PER_WARP + j) * 4;
                if (bb < 32) {
                    if (v0 > 0.0f) mask0 |= (1u << (bb + 0)); else v0 = 0.0f;
                    if (v1 > 0.0f) mask0 |= (1u << (bb + 1)); else v1 = 0.0f;
                    if (v2 > 0.0f) mask0 |= (1u << (bb + 2)); else v2 = 0.0f;
                    if (v3 > 0.0f) mask0 |= (1u << (bb + 3)); else v3 = 0.0f;
                } else {
                    int b2 = bb - 32;
                    if (v0 > 0.0f) mask1 |= (1u << (b2 + 0)); else v0 = 0.0f;
                    if (v1 > 0.0f) mask1 |= (1u << (b2 + 1)); else v1 = 0.0f;
                    if (v2 > 0.0f) mask1 |= (1u << (b2 + 2)); else v2 = 0.0f;
                    if (v3 > 0.0f) mask1 |= (1u << (b2 + 3)); else v3 = 0.0f;
                }
                if (loss_l1) local_l1 += v0 + v1 + v2 + v3;
                *reinterpret_cast<__half2*>(&sC[r0 * LD_M + col]) = __floats2half2_rn(v0, v1);
                *reinterpret_cast<__half2*>(&sC[r1 * LD_M + col]) = __floats2half2_rn(v2, v3);
            }
        }
        __syncthreads();

        // GEMM 2: Yhat[BT, 64] = C[BT, M] @ D[M, 64]
        float r_acc[YHAT_M16][4][4];
        #pragma unroll
        for (int i = 0; i < YHAT_M16; ++i)
            #pragma unroll
            for (int j = 0; j < 4; ++j)
                r_acc[i][j][0] = r_acc[i][j][1] = r_acc[i][j][2] = r_acc[i][j][3] = 0.0f;

        #pragma unroll
        for (int kk = 0; kk < M_VAL; kk += 16) {
            uint32_t a[YHAT_M16][4];
            #pragma unroll
            for (int i = 0; i < YHAT_M16; ++i)
                load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sC, wb_r_yhat + i * 16, kk, LD_M, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sD, kk, wb_c + j2 * 16, LD_64, lane);
                #pragma unroll
                for (int i = 0; i < YHAT_M16; ++i) {
                    mma_m16n8k16(r_acc[i][2*j2][0], r_acc[i][2*j2][1], r_acc[i][2*j2][2], r_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(r_acc[i][2*j2+1][0], r_acc[i][2*j2+1][1], r_acc[i][2*j2+1][2], r_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }

        #pragma unroll
        for (int i = 0; i < YHAT_M16; ++i) {
            int r0 = wb_r_yhat + i * 16 + g_id;
            int r1 = r0 + 8;
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                int col = wb_c + j * 8 + 2 * t_in_g;
                float2 y01 = __half22float2(*reinterpret_cast<const __half2*>(&sY[r0 * LD_64 + col]));
                float2 y23 = __half22float2(*reinterpret_cast<const __half2*>(&sY[r1 * LD_64 + col]));
                float d0 = r_acc[i][j][0] - y01.x;
                float d1 = r_acc[i][j][1] - y01.y;
                float d2 = r_acc[i][j][2] - y23.x;
                float d3 = r_acc[i][j][3] - y23.y;
                if (loss_mse) local_mse += 0.5f * (d0*d0 + d1*d1 + d2*d2 + d3*d3);
                *reinterpret_cast<__half2*>(&sR[r0 * LD_64 + col]) = __floats2half2_rn(d0 * GRAD_SCALE, d1 * GRAD_SCALE);
                *reinterpret_cast<__half2*>(&sR[r1 * LD_64 + col]) = __floats2half2_rn(d2 * GRAD_SCALE, d3 * GRAD_SCALE);
            }
        }
        __syncthreads();

        // GEMM 3: gD[M, 64] += C^T[M, BT] @ R[BT, 64]
        #pragma unroll
        for (int kk = 0; kk < BT; kk += 16) {
            uint32_t a[GD_M16][4];
            #pragma unroll
            for (int i = 0; i < GD_M16; ++i)
                load_A_tr(a[i][0], a[i][1], a[i][2], a[i][3], sC, kk, wb_r_gd + i * 16, LD_M, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sR, kk, wb_c + j2 * 16, LD_64, lane);
                #pragma unroll
                for (int i = 0; i < GD_M16; ++i) {
                    mma_m16n8k16(gd_acc[i][2*j2][0], gd_acc[i][2*j2][1], gd_acc[i][2*j2][2], gd_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(gd_acc[i][2*j2+1][0], gd_acc[i][2*j2+1][1], gd_acc[i][2*j2+1][2], gd_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }
        __syncthreads();

        // GEMM 4: dH[BT, M] = (R[BT, 64] @ D^T[64, M] + S*lam) * mask
        #pragma unroll
        for (int i = 0; i < WM_M16; ++i)
            #pragma unroll
            for (int j = 0; j < N8_PER_WARP; ++j)
                c_acc[i][j][0] = c_acc[i][j][1] = c_acc[i][j][2] = c_acc[i][j][3] = 0.0f;

        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += 16) {
            uint32_t a[WM_M16][4];
            #pragma unroll
            for (int i = 0; i < WM_M16; ++i)
                load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sR, wa_r + i * 16, kk, LD_64, lane);
            #pragma unroll
            for (int j2 = 0; j2 < N16_PER_WARP; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_tr(b0_0, b1_0, b0_1, b1_1, sD, wa_c + j2 * 16, kk, LD_64, lane);
                #pragma unroll
                for (int i = 0; i < WM_M16; ++i) {
                    mma_m16n8k16(c_acc[i][2*j2][0], c_acc[i][2*j2][1], c_acc[i][2*j2][2], c_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(c_acc[i][2*j2+1][0], c_acc[i][2*j2+1][1], c_acc[i][2*j2+1][2], c_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }

        #pragma unroll
        for (int i = 0; i < WM_M16; ++i) {
            int r0 = wa_r + i * 16 + g_id;
            int r1 = r0 + 8;
            #pragma unroll
            for (int j = 0; j < N8_PER_WARP; ++j) {
                int col = wa_c + j * 8 + 2 * t_in_g;
                int bb = (i * N8_PER_WARP + j) * 4;
                uint32_t m = (bb < 32) ? (mask0 >> bb) : (mask1 >> (bb - 32));
                float v0 = (m & 1u) ? (c_acc[i][j][0] + lam_scaled) : 0.0f;
                float v1 = (m & 2u) ? (c_acc[i][j][1] + lam_scaled) : 0.0f;
                float v2 = (m & 4u) ? (c_acc[i][j][2] + lam_scaled) : 0.0f;
                float v3 = (m & 8u) ? (c_acc[i][j][3] + lam_scaled) : 0.0f;
                gb_acc[j][0] += v0 + v2;
                gb_acc[j][1] += v1 + v3;
                *reinterpret_cast<__half2*>(&sC[r0 * LD_M + col]) = __floats2half2_rn(v0, v1);
                *reinterpret_cast<__half2*>(&sC[r1 * LD_M + col]) = __floats2half2_rn(v2, v3);
            }
        }
        __syncthreads();

        // GEMM 5: gW[64, M] += Y^T[64, BT] @ dH[BT, M]
        #pragma unroll
        for (int kk = 0; kk < BT; kk += 16) {
            uint32_t a[2][4];
            load_A_tr(a[0][0], a[0][1], a[0][2], a[0][3], sY, kk, wa_gw_r + 0, LD_64, lane);
            load_A_tr(a[1][0], a[1][1], a[1][2], a[1][3], sY, kk, wa_gw_r + 16, LD_64, lane);
            #pragma unroll
            for (int j2 = 0; j2 < N16_PER_WARP; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sC, kk, wa_c + j2 * 16, LD_M, lane);
                #pragma unroll
                for (int i = 0; i < 2; ++i) {
                    mma_m16n8k16(gw_acc[i][2*j2][0], gw_acc[i][2*j2][1], gw_acc[i][2*j2][2], gw_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(gw_acc[i][2*j2+1][0], gw_acc[i][2*j2+1][1], gw_acc[i][2*j2+1][2], gw_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }
        buf ^= 1;
    }

    float* gD_k = gD + (size_t)k * M_VAL * N_DIM;
    float* gW_k = gW + (size_t)k * N_DIM * M_VAL;
    float* gb_k = gb + (size_t)k * M_VAL;

    #pragma unroll
    for (int i = 0; i < GD_M16; ++i) {
        int r0 = wb_r_gd + i * 16 + g_id;
        int r1 = r0 + 8;
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            int col = wb_c + j * 8 + 2 * t_in_g;
            atomicAdd(&gD_k[r0 * N_DIM + col + 0], gd_acc[i][j][0]);
            atomicAdd(&gD_k[r0 * N_DIM + col + 1], gd_acc[i][j][1]);
            atomicAdd(&gD_k[r1 * N_DIM + col + 0], gd_acc[i][j][2]);
            atomicAdd(&gD_k[r1 * N_DIM + col + 1], gd_acc[i][j][3]);
        }
    }
    #pragma unroll
    for (int i = 0; i < 2; ++i) {
        int r0 = wa_gw_r + i * 16 + g_id;
        int r1 = r0 + 8;
        #pragma unroll
        for (int j = 0; j < N8_PER_WARP; ++j) {
            int col = wa_c + j * 8 + 2 * t_in_g;
            atomicAdd(&gW_k[r0 * M_VAL + col + 0], gw_acc[i][j][0]);
            atomicAdd(&gW_k[r0 * M_VAL + col + 1], gw_acc[i][j][1]);
            atomicAdd(&gW_k[r1 * M_VAL + col + 0], gw_acc[i][j][2]);
            atomicAdd(&gW_k[r1 * M_VAL + col + 1], gw_acc[i][j][3]);
        }
    }
    #pragma unroll
    for (int j = 0; j < N8_PER_WARP; ++j) {
        float v0 = gb_acc[j][0], v1 = gb_acc[j][1];
        v0 += __shfl_down_sync(0xffffffff, v0, 16);
        v1 += __shfl_down_sync(0xffffffff, v1, 16);
        v0 += __shfl_down_sync(0xffffffff, v0, 8);
        v1 += __shfl_down_sync(0xffffffff, v1, 8);
        v0 += __shfl_down_sync(0xffffffff, v0, 4);
        v1 += __shfl_down_sync(0xffffffff, v1, 4);
        if (g_id == 0) {
            int col = wa_c + j * 8 + 2 * t_in_g;
            atomicAdd(&gb_k[col + 0], v0);
            atomicAdd(&gb_k[col + 1], v1);
        }
    }
    if (loss_mse) {
        for (int off = 16; off > 0; off >>= 1) {
            local_mse += __shfl_down_sync(0xffffffff, local_mse, off);
            local_l1 += __shfl_down_sync(0xffffffff, local_l1, off);
        }
        if (lane == 0) {
            atomicAdd(&loss_mse[k], local_mse);
            atomicAdd(&loss_l1[k], local_l1);
        }
    }
}

// ============================================================================
// HIGH-THROUGHPUT M = 512 TWO-PASS KERNELS (BT=256 fwd, BT=128 bwd!)
// Pass 1 (fwd_m512_bt256): loads W_m0 & D_m0 ONCE for 256 samples (4x less W/D traffic!)
// Pass 2 (bwd_m512_bt128): BT=128, double-buffered, 107 KB SMEM, 2x fewer syncs & loads!
// ============================================================================
__global__ void __launch_bounds__(256, 1) fwd_m512_bt256_kernel(
    const __half* __restrict__ Y_h,
    const __half* __restrict__ W_h,
    const __half* __restrict__ D_h,
    const float* __restrict__ b_f,
    __half* __restrict__ R_chunk,
    float* __restrict__ loss_mse,
    float* __restrict__ loss_l1,
    int n_start, int n_chunk, int M
) {
    constexpr int BT = 256;
    constexpr int LD_64 = 72;
    constexpr int LD_128 = 136;

    extern __shared__ char smem_raw[];
    __half* sY = reinterpret_cast<__half*>(smem_raw);       // 256 * 72 = 36,864 B
    __half* sWD0 = sY + BT * LD_64;                         // 128 * 72 = 18,432 B (W tile)
    __half* sWD1 = sWD0 + 128 * LD_64;                      // 128 * 72 = 18,432 B (D tile)
    __half* sC = sWD1 + 128 * LD_64;                        // 256 * 136 = 69,632 B
    float* sb = reinterpret_cast<float*>(sC + BT * LD_128); // 512 B -> 143.8 KB < 164 KB!

    const int tile_idx = blockIdx.x;
    const int k = blockIdx.y;
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    const int g_id = lane >> 2;
    const int t_in_g = lane & 3;

    const int wa_r = (warp_id >> 2) * 64;
    const int wa_c = (warp_id & 3) * 32;
    const int wb_r = (warp_id >> 1) * 64;
    const int wb_c = (warp_id & 1) * 32;

    const int row_base = n_start + tile_idx * BT;
    const __half* W_k = W_h + (size_t)k * N_DIM * M;
    const __half* D_k = D_h + (size_t)k * M * N_DIM;
    const float* b_k = b_f + (size_t)k * M;

    // Async load sY and first W tile together!
    async_load_tile<BT, N_DIM, LD_64>(sY, Y_h + (size_t)row_base * N_DIM, N_DIM, tid);
    async_load_tile<N_DIM, 128, LD_128>(sWD0, W_k, M, tid);
    cp_async_commit();

    float r_acc[4][4][4];
    #pragma unroll
    for (int i = 0; i < 4; ++i)
        #pragma unroll
        for (int j = 0; j < 4; ++j)
            r_acc[i][j][0] = r_acc[i][j][1] = r_acc[i][j][2] = r_acc[i][j][3] = 0.0f;
    float local_l1 = 0.0f;

    for (int m0 = 0; m0 < M; m0 += 128) {
        if (tid < 128) sb[tid] = b_k[m0 + tid];
        cp_async_wait<0>();
        __syncthreads();
        // Prefetch D[m0:m0+128] into sWD1 while we compute C = Y @ W!
        async_load_tile<128, N_DIM, LD_64>(sWD1, D_k + (size_t)m0 * N_DIM, N_DIM, tid);
        cp_async_commit();

        float b_reg[4][2];
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            int col = wa_c + j * 8 + 2 * t_in_g;
            b_reg[j][0] = sb[col];
            b_reg[j][1] = sb[col + 1];
        }

        // Compute C[256, 128] in two 128-row halves using sWD0!
        #pragma unroll
        for (int half_idx = 0; half_idx < 2; ++half_idx) {
            int r_off = half_idx * 128 + wa_r;
            float c_acc[4][4][4];
            #pragma unroll
            for (int i = 0; i < 4; ++i)
                #pragma unroll
                for (int j = 0; j < 4; ++j)
                    c_acc[i][j][0] = c_acc[i][j][1] = c_acc[i][j][2] = c_acc[i][j][3] = 0.0f;

            #pragma unroll
            for (int kk = 0; kk < N_DIM; kk += 16) {
                uint32_t a[4][4];
                #pragma unroll
                for (int i = 0; i < 4; ++i)
                    load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sY, r_off + i * 16, kk, LD_64, lane);
                #pragma unroll
                for (int j2 = 0; j2 < 2; ++j2) {
                    uint32_t b0_0, b1_0, b0_1, b1_1;
                    load_B2_rm(b0_0, b1_0, b0_1, b1_1, sWD0, kk, wa_c + j2 * 16, LD_128, lane);
                    #pragma unroll
                    for (int i = 0; i < 4; ++i) {
                        mma_m16n8k16(c_acc[i][2*j2][0], c_acc[i][2*j2][1], c_acc[i][2*j2][2], c_acc[i][2*j2][3],
                                     a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                        mma_m16n8k16(c_acc[i][2*j2+1][0], c_acc[i][2*j2+1][1], c_acc[i][2*j2+1][2], c_acc[i][2*j2+1][3],
                                     a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                    }
                }
            }
            #pragma unroll
            for (int i = 0; i < 4; ++i) {
                int r0 = r_off + i * 16 + g_id;
                int r1 = r0 + 8;
                #pragma unroll
                for (int j = 0; j < 4; ++j) {
                    int col = wa_c + j * 8 + 2 * t_in_g;
                    float v0 = fmaxf(c_acc[i][j][0] + b_reg[j][0], 0.0f);
                    float v1 = fmaxf(c_acc[i][j][1] + b_reg[j][1], 0.0f);
                    float v2 = fmaxf(c_acc[i][j][2] + b_reg[j][0], 0.0f);
                    float v3 = fmaxf(c_acc[i][j][3] + b_reg[j][1], 0.0f);
                    if (loss_l1) local_l1 += v0 + v1 + v2 + v3;
                    *reinterpret_cast<__half2*>(&sC[r0 * LD_128 + col]) = __floats2half2_rn(v0, v1);
                    *reinterpret_cast<__half2*>(&sC[r1 * LD_128 + col]) = __floats2half2_rn(v2, v3);
                }
            }
        }
        cp_async_wait<0>();
        __syncthreads();
        // Prefetch next W tile into sWD0 while we compute Yhat += C @ D!
        if (m0 + 128 < M) {
            async_load_tile<N_DIM, 128, LD_128>(sWD0, W_k + m0 + 128, M, tid);
            cp_async_commit();
        }

        #pragma unroll
        for (int kk = 0; kk < 128; kk += 16) {
            uint32_t a[4][4];
            #pragma unroll
            for (int i = 0; i < 4; ++i)
                load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sC, wb_r + i * 16, kk, LD_128, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sWD1, kk, wb_c + j2 * 16, LD_64, lane);
                #pragma unroll
                for (int i = 0; i < 4; ++i) {
                    mma_m16n8k16(r_acc[i][2*j2][0], r_acc[i][2*j2][1], r_acc[i][2*j2][2], r_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(r_acc[i][2*j2+1][0], r_acc[i][2*j2+1][1], r_acc[i][2*j2+1][2], r_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }
        __syncthreads();
    }

    __half* R_out = R_chunk + ((size_t)k * n_chunk + (size_t)tile_idx * BT) * N_DIM;
    float local_mse = 0.0f;
    #pragma unroll
    for (int i = 0; i < 4; ++i) {
        int r0 = wb_r + i * 16 + g_id;
        int r1 = r0 + 8;
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            int col = wb_c + j * 8 + 2 * t_in_g;
            float2 y01 = __half22float2(*reinterpret_cast<const __half2*>(&sY[r0 * LD_64 + col]));
            float2 y23 = __half22float2(*reinterpret_cast<const __half2*>(&sY[r1 * LD_64 + col]));
            float d0 = r_acc[i][j][0] - y01.x;
            float d1 = r_acc[i][j][1] - y01.y;
            float d2 = r_acc[i][j][2] - y23.x;
            float d3 = r_acc[i][j][3] - y23.y;
            if (loss_mse) local_mse += 0.5f * (d0*d0 + d1*d1 + d2*d2 + d3*d3);
            *reinterpret_cast<__half2*>(&R_out[r0 * N_DIM + col]) = __floats2half2_rn(d0 * GRAD_SCALE, d1 * GRAD_SCALE);
            *reinterpret_cast<__half2*>(&R_out[r1 * N_DIM + col]) = __floats2half2_rn(d2 * GRAD_SCALE, d3 * GRAD_SCALE);
        }
    }
    if (loss_mse) {
        for (int off = 16; off > 0; off >>= 1) {
            local_mse += __shfl_down_sync(0xffffffff, local_mse, off);
            local_l1 += __shfl_down_sync(0xffffffff, local_l1, off);
        }
        if (lane == 0) {
            atomicAdd(&loss_mse[k], local_mse);
            atomicAdd(&loss_l1[k], local_l1);
        }
    }
}

__global__ void __launch_bounds__(256, 1) bwd_m512_bt128_kernel(
    const __half* __restrict__ Y_h,
    const __half* __restrict__ R_chunk,
    const __half* __restrict__ W_h,
    const __half* __restrict__ D_h,
    const float* __restrict__ b_f,
    const float* __restrict__ lam_f,
    float* __restrict__ gW,
    float* __restrict__ gD,
    float* __restrict__ gb,
    int n_start, int n_chunk, int M
) {
    constexpr int BT = 128;
    constexpr int LD_64 = 72;
    constexpr int LD_128 = 136;

    extern __shared__ char smem_raw[];
    __half* sW = reinterpret_cast<__half*>(smem_raw);
    __half* sD = sW + N_DIM * LD_128;
    __half* sY0 = sD + 128 * LD_64;
    __half* sR0 = sY0 + BT * LD_64;
    __half* sY1 = sR0 + BT * LD_64;
    __half* sR1 = sY1 + BT * LD_64;
    __half* sC = sR1 + BT * LD_64;
    float* sb = reinterpret_cast<float*>(sC + BT * LD_128); // 17.4+18.4+73.7+34.8+0.5 = 144.8 KB < 164 KB!

    const int mb = blockIdx.x;
    const int k = blockIdx.y;
    const int slice_id = blockIdx.z;
    const int num_slices = gridDim.z;
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int lane = tid & 31;
    const int g_id = lane >> 2;
    const int t_in_g = lane & 3;

    const int wa_r = (warp_id >> 2) * 64;
    const int wa_c = (warp_id & 3) * 32;
    const int wa_gw_r = (warp_id >> 2) * 32;
    const int wb_r_gd = (warp_id >> 1) * 32;
    const int wb_c = (warp_id & 1) * 32;

    const int m0 = mb * 128;
    const __half* W_k = W_h + (size_t)k * N_DIM * M + m0;
    const __half* D_k = D_h + (size_t)k * M * N_DIM + (size_t)m0 * N_DIM;
    const float* b_k = b_f + (size_t)k * M + m0;
    const float lam_scaled = lam_f[k] * GRAD_SCALE;

    sync_load_tile<N_DIM, 128, LD_128>(sW, W_k, M, tid);
    sync_load_tile<128, N_DIM, LD_64>(sD, D_k, N_DIM, tid);
    if (tid < 128) sb[tid] = b_k[tid];

    const int total_tiles = n_chunk / BT;
    const int t_begin = (slice_id * total_tiles) / num_slices;
    const int t_end = ((slice_id + 1) * total_tiles) / num_slices;

    if (t_begin < t_end) {
        async_load_tile<BT, N_DIM, LD_64>(sY0, Y_h + (size_t)(n_start + t_begin * BT) * N_DIM, N_DIM, tid);
        async_load_tile<BT, N_DIM, LD_64>(sR0, R_chunk + ((size_t)k * n_chunk + (size_t)t_begin * BT) * N_DIM, N_DIM, tid);
        cp_async_commit();
    }

    __syncthreads();
    float b_reg[4][2];
    #pragma unroll
    for (int j = 0; j < 4; ++j) {
        int col = wa_c + j * 8 + 2 * t_in_g;
        b_reg[j][0] = sb[col];
        b_reg[j][1] = sb[col + 1];
    }

    float gd_acc[2][4][4], gw_acc[2][4][4], gb_acc[4][2];
    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            gd_acc[i][j][0] = gd_acc[i][j][1] = gd_acc[i][j][2] = gd_acc[i][j][3] = 0.0f;
            gw_acc[i][j][0] = gw_acc[i][j][1] = gw_acc[i][j][2] = gw_acc[i][j][3] = 0.0f;
        }
    #pragma unroll
    for (int j = 0; j < 4; ++j) gb_acc[j][0] = gb_acc[j][1] = 0.0f;

    int buf = 0;
    for (int t = t_begin; t < t_end; ++t) {
        cp_async_wait<0>();
        __syncthreads();
        __half* sY = (buf == 0) ? sY0 : sY1;
        __half* sR = (buf == 0) ? sR0 : sR1;
        __half* sY_n = (buf == 0) ? sY1 : sY0;
        __half* sR_n = (buf == 0) ? sR1 : sR0;
        if (t + 1 < t_end) {
            async_load_tile<BT, N_DIM, LD_64>(sY_n, Y_h + (size_t)(n_start + (t + 1) * BT) * N_DIM, N_DIM, tid);
            async_load_tile<BT, N_DIM, LD_64>(sR_n, R_chunk + ((size_t)k * n_chunk + (size_t)(t + 1) * BT) * N_DIM, N_DIM, tid);
            cp_async_commit();
        }

        // C_mb[128, 128] = ReLU(Y @ W_mb + b_mb)
        float c_acc[4][4][4];
        #pragma unroll
        for (int i = 0; i < 4; ++i)
            #pragma unroll
            for (int j = 0; j < 4; ++j)
                c_acc[i][j][0] = c_acc[i][j][1] = c_acc[i][j][2] = c_acc[i][j][3] = 0.0f;

        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += 16) {
            uint32_t a[4][4];
            #pragma unroll
            for (int i = 0; i < 4; ++i)
                load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sY, wa_r + i * 16, kk, LD_64, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sW, kk, wa_c + j2 * 16, LD_128, lane);
                #pragma unroll
                for (int i = 0; i < 4; ++i) {
                    mma_m16n8k16(c_acc[i][2*j2][0], c_acc[i][2*j2][1], c_acc[i][2*j2][2], c_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(c_acc[i][2*j2+1][0], c_acc[i][2*j2+1][1], c_acc[i][2*j2+1][2], c_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }

        uint32_t mask0 = 0u, mask1 = 0u;
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int r0 = wa_r + i * 16 + g_id;
            int r1 = r0 + 8;
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                int col = wa_c + j * 8 + 2 * t_in_g;
                float v0 = c_acc[i][j][0] + b_reg[j][0];
                float v1 = c_acc[i][j][1] + b_reg[j][1];
                float v2 = c_acc[i][j][2] + b_reg[j][0];
                float v3 = c_acc[i][j][3] + b_reg[j][1];
                int bb = (i * 4 + j) * 4;
                if (bb < 32) {
                    if (v0 > 0.0f) mask0 |= (1u << (bb + 0)); else v0 = 0.0f;
                    if (v1 > 0.0f) mask0 |= (1u << (bb + 1)); else v1 = 0.0f;
                    if (v2 > 0.0f) mask0 |= (1u << (bb + 2)); else v2 = 0.0f;
                    if (v3 > 0.0f) mask0 |= (1u << (bb + 3)); else v3 = 0.0f;
                } else {
                    int b2 = bb - 32;
                    if (v0 > 0.0f) mask1 |= (1u << (b2 + 0)); else v0 = 0.0f;
                    if (v1 > 0.0f) mask1 |= (1u << (b2 + 1)); else v1 = 0.0f;
                    if (v2 > 0.0f) mask1 |= (1u << (b2 + 2)); else v2 = 0.0f;
                    if (v3 > 0.0f) mask1 |= (1u << (b2 + 3)); else v3 = 0.0f;
                }
                *reinterpret_cast<__half2*>(&sC[r0 * LD_128 + col]) = __floats2half2_rn(v0, v1);
                *reinterpret_cast<__half2*>(&sC[r1 * LD_128 + col]) = __floats2half2_rn(v2, v3);
            }
        }
        __syncthreads();

        // gD_mb += C_mb^T @ R
        #pragma unroll
        for (int kk = 0; kk < BT; kk += 16) {
            uint32_t a[2][4];
            load_A_tr(a[0][0], a[0][1], a[0][2], a[0][3], sC, kk, wb_r_gd + 0, LD_128, lane);
            load_A_tr(a[1][0], a[1][1], a[1][2], a[1][3], sC, kk, wb_r_gd + 16, LD_128, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sR, kk, wb_c + j2 * 16, LD_64, lane);
                #pragma unroll
                for (int i = 0; i < 2; ++i) {
                    mma_m16n8k16(gd_acc[i][2*j2][0], gd_acc[i][2*j2][1], gd_acc[i][2*j2][2], gd_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(gd_acc[i][2*j2+1][0], gd_acc[i][2*j2+1][1], gd_acc[i][2*j2+1][2], gd_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }
        __syncthreads();

        // dH_mb = (R @ D_mb^T + S*lam) * mask
        #pragma unroll
        for (int i = 0; i < 4; ++i)
            #pragma unroll
            for (int j = 0; j < 4; ++j)
                c_acc[i][j][0] = c_acc[i][j][1] = c_acc[i][j][2] = c_acc[i][j][3] = 0.0f;

        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += 16) {
            uint32_t a[4][4];
            #pragma unroll
            for (int i = 0; i < 4; ++i)
                load_A_rm(a[i][0], a[i][1], a[i][2], a[i][3], sR, wa_r + i * 16, kk, LD_64, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_tr(b0_0, b1_0, b0_1, b1_1, sD, wa_c + j2 * 16, kk, LD_64, lane);
                #pragma unroll
                for (int i = 0; i < 4; ++i) {
                    mma_m16n8k16(c_acc[i][2*j2][0], c_acc[i][2*j2][1], c_acc[i][2*j2][2], c_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(c_acc[i][2*j2+1][0], c_acc[i][2*j2+1][1], c_acc[i][2*j2+1][2], c_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }
        #pragma unroll
        for (int i = 0; i < 4; ++i) {
            int r0 = wa_r + i * 16 + g_id;
            int r1 = r0 + 8;
            #pragma unroll
            for (int j = 0; j < 4; ++j) {
                int col = wa_c + j * 8 + 2 * t_in_g;
                int bb = (i * 4 + j) * 4;
                uint32_t m = (bb < 32) ? (mask0 >> bb) : (mask1 >> (bb - 32));
                float v0 = (m & 1u) ? (c_acc[i][j][0] + lam_scaled) : 0.0f;
                float v1 = (m & 2u) ? (c_acc[i][j][1] + lam_scaled) : 0.0f;
                float v2 = (m & 4u) ? (c_acc[i][j][2] + lam_scaled) : 0.0f;
                float v3 = (m & 8u) ? (c_acc[i][j][3] + lam_scaled) : 0.0f;
                gb_acc[j][0] += v0 + v2;
                gb_acc[j][1] += v1 + v3;
                *reinterpret_cast<__half2*>(&sC[r0 * LD_128 + col]) = __floats2half2_rn(v0, v1);
                *reinterpret_cast<__half2*>(&sC[r1 * LD_128 + col]) = __floats2half2_rn(v2, v3);
            }
        }
        __syncthreads();

        // gW_mb += Y^T @ dH_mb
        #pragma unroll
        for (int kk = 0; kk < BT; kk += 16) {
            uint32_t a[2][4];
            load_A_tr(a[0][0], a[0][1], a[0][2], a[0][3], sY, kk, wa_gw_r + 0, LD_64, lane);
            load_A_tr(a[1][0], a[1][1], a[1][2], a[1][3], sY, kk, wa_gw_r + 16, LD_64, lane);
            #pragma unroll
            for (int j2 = 0; j2 < 2; ++j2) {
                uint32_t b0_0, b1_0, b0_1, b1_1;
                load_B2_rm(b0_0, b1_0, b0_1, b1_1, sC, kk, wa_c + j2 * 16, LD_128, lane);
                #pragma unroll
                for (int i = 0; i < 2; ++i) {
                    mma_m16n8k16(gw_acc[i][2*j2][0], gw_acc[i][2*j2][1], gw_acc[i][2*j2][2], gw_acc[i][2*j2][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_0, b1_0);
                    mma_m16n8k16(gw_acc[i][2*j2+1][0], gw_acc[i][2*j2+1][1], gw_acc[i][2*j2+1][2], gw_acc[i][2*j2+1][3],
                                 a[i][0], a[i][1], a[i][2], a[i][3], b0_1, b1_1);
                }
            }
        }
        buf ^= 1;
    }

    float* gD_k = gD + (size_t)k * M * N_DIM + (size_t)m0 * N_DIM;
    float* gW_k = gW + (size_t)k * N_DIM * M + m0;
    float* gb_k = gb + (size_t)k * M + m0;

    #pragma unroll
    for (int i = 0; i < 2; ++i) {
        int r0 = wb_r_gd + i * 16 + g_id;
        int r1 = r0 + 8;
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            int col = wb_c + j * 8 + 2 * t_in_g;
            atomicAdd(&gD_k[r0 * N_DIM + col + 0], gd_acc[i][j][0]);
            atomicAdd(&gD_k[r0 * N_DIM + col + 1], gd_acc[i][j][1]);
            atomicAdd(&gD_k[r1 * N_DIM + col + 0], gd_acc[i][j][2]);
            atomicAdd(&gD_k[r1 * N_DIM + col + 1], gd_acc[i][j][3]);
        }
    }
    #pragma unroll
    for (int i = 0; i < 2; ++i) {
        int r0 = wa_gw_r + i * 16 + g_id;
        int r1 = r0 + 8;
        #pragma unroll
        for (int j = 0; j < 4; ++j) {
            int col = wa_c + j * 8 + 2 * t_in_g;
            atomicAdd(&gW_k[r0 * M + col + 0], gw_acc[i][j][0]);
            atomicAdd(&gW_k[r0 * M + col + 1], gw_acc[i][j][1]);
            atomicAdd(&gW_k[r1 * M + col + 0], gw_acc[i][j][2]);
            atomicAdd(&gW_k[r1 * M + col + 1], gw_acc[i][j][3]);
        }
    }
    #pragma unroll
    for (int j = 0; j < 4; ++j) {
        float v0 = gb_acc[j][0], v1 = gb_acc[j][1];
        v0 += __shfl_down_sync(0xffffffff, v0, 16);
        v1 += __shfl_down_sync(0xffffffff, v1, 16);
        v0 += __shfl_down_sync(0xffffffff, v0, 8);
        v1 += __shfl_down_sync(0xffffffff, v1, 8);
        v0 += __shfl_down_sync(0xffffffff, v0, 4);
        v1 += __shfl_down_sync(0xffffffff, v1, 4);
        if (g_id == 0) {
            int col = wa_c + j * 8 + 2 * t_in_g;
            atomicAdd(&gb_k[col + 0], v0);
            atomicAdd(&gb_k[col + 1], v1);
        }
    }
}

__global__ void adam_wb_fp16_kernel(
    float* __restrict__ p, __half* __restrict__ p_h,
    float* __restrict__ g, float* __restrict__ m1, float* __restrict__ m2,
    int total, float inv_scale, float lr, float beta1, float beta2, float eps, float bc1, float bc2
) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= total) return;
    float grad = g[i] * inv_scale; g[i] = 0.0f;
    float v1 = beta1 * m1[i] + (1.0f - beta1) * grad;
    float v2 = beta2 * m2[i] + (1.0f - beta2) * grad * grad;
    m1[i] = v1; m2[i] = v2;
    float nv = p[i] - lr * (v1 / bc1) / (sqrtf(v2 / bc2) + eps);
    p[i] = nv;
    if (p_h) p_h[i] = __float2half_rn(nv);
}

__global__ void adam_d_norm_fp16_kernel(
    float* __restrict__ D, __half* __restrict__ D_h,
    float* __restrict__ gD, float* __restrict__ m1, float* __restrict__ m2,
    int total_atoms, float inv_scale, float lr, float beta1, float beta2, float eps, float bc1, float bc2
) {
    int atom = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (atom >= total_atoms) return;
    int lane = threadIdx.x & 31;
    int base = atom * N_DIM;
    int i0 = base + lane, i1 = base + lane + 32;
    float g0 = gD[i0] * inv_scale; gD[i0] = 0.0f;
    float g1 = gD[i1] * inv_scale; gD[i1] = 0.0f;
    float v1_0 = beta1 * m1[i0] + (1.0f - beta1) * g0;
    float v2_0 = beta2 * m2[i0] + (1.0f - beta2) * g0 * g0;
    m1[i0] = v1_0; m2[i0] = v2_0;
    float d0 = D[i0] - lr * (v1_0 / bc1) / (sqrtf(v2_0 / bc2) + eps);
    float v1_1 = beta1 * m1[i1] + (1.0f - beta1) * g1;
    float v2_1 = beta2 * m2[i1] + (1.0f - beta2) * g1 * g1;
    m1[i1] = v1_1; m2[i1] = v2_1;
    float d1 = D[i1] - lr * (v1_1 / bc1) / (sqrtf(v2_1 / bc2) + eps);
    float nsq = d0 * d0 + d1 * d1;
    for (int off = 16; off > 0; off >>= 1) nsq += __shfl_xor_sync(0xffffffff, nsq, off);
    float inv_norm = 1.0f / fmaxf(sqrtf(nsq), 1e-12f);
    d0 *= inv_norm; d1 *= inv_norm;
    D[i0] = d0; D[i1] = d1;
    D_h[i0] = __float2half_rn(d0);
    D_h[i1] = __float2half_rn(d1);
}

static int best_slices(int base_blocks, int total_tiles, int target_waves) {
    int target_blocks = target_waves * 108;
    int s = (target_blocks + base_blocks - 1) / base_blocks;
    if (s < 1) s = 1;
    if (s > total_tiles) s = total_tiles;
    // Try to hit exact multiple of 108 if base_blocks divides a small multiple
    if (base_blocks == 20 && total_tiles >= 27) return 27; // 540 = 5 * 108!
    if (base_blocks == 80 && total_tiles >= 27) return 27; // 2160 = 20 * 108!
    if (base_blocks == 80 && total_tiles >= 27 / 2) return 14; // ~1120
    return s;
}

extern "C" {
void sae_run_fp16_fast(
    const __half* Y_h,
    float* W_f, __half* W_h, float* D_f, __half* D_h, float* b_f, const float* lam_f,
    float* gW, float* gD, float* gb,
    float* m1W, float* m2W, float* m1D, float* m2D, float* m1b, float* m2b,
    __half* R_chunk, float* loss_mse, float* loss_l1,
    int N, int M, int K, int start_step, int num_steps, int batch_size, int n_chunk,
    float lr, float beta1, float beta2, float eps, int compute_final_loss
) {
    const int total_W = K * N_DIM * M;
    const int total_b = K * M;
    const int total_atoms = K * M;
    const float inv_scale = 1.0f / ((float)batch_size * GRAD_SCALE);
    const int num_batches = N / batch_size;

    double b1_pow = pow((double)beta1, (double)start_step);
    double b2_pow = pow((double)beta2, (double)start_step);

    if (M == 128) {
        constexpr int BT = 128;
        constexpr size_t smem = (N_DIM * 136 + 128 * 72 + 2 * BT * 72 + BT * 136 + BT * 72) * sizeof(__half) + 128 * sizeof(float);
        cudaFuncSetAttribute(fused_1pass_kernel<128, BT>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)smem);
        int slices = best_slices(K, batch_size / BT, 5);
        dim3 grid(slices, K);
        for (int s = 0; s < num_steps; ++s) {
            int step_idx = start_step + s;
            int b_start = (batch_size == N) ? 0 : ((step_idx % num_batches) * batch_size);
            int want_loss = (compute_final_loss && (s == num_steps - 1)) ? 1 : 0;
            if (want_loss) { cudaMemset(loss_mse, 0, K * sizeof(float)); cudaMemset(loss_l1, 0, K * sizeof(float)); }
            fused_1pass_kernel<128, BT><<<grid, 256, smem>>>(
                Y_h, W_h, D_h, b_f, lam_f, gW, gD, gb,
                want_loss ? loss_mse : nullptr, want_loss ? loss_l1 : nullptr,
                b_start, batch_size
            );
            b1_pow *= (double)beta1; b2_pow *= (double)beta2;
            float bc1 = (float)(1.0 - b1_pow), bc2 = (float)(1.0 - b2_pow);
            adam_wb_fp16_kernel<<<(total_W + 255) / 256, 256>>>(W_f, W_h, gW, m1W, m2W, total_W, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
            adam_wb_fp16_kernel<<<(total_b + 255) / 256, 256>>>(b_f, nullptr, gb, m1b, m2b, total_b, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
            adam_d_norm_fp16_kernel<<<(total_atoms * 32 + 255) / 256, 256>>>(D_f, D_h, gD, m1D, m2D, total_atoms, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
        }
    } else if (M == 256) {
        constexpr int BT = 64;
        constexpr size_t smem = (N_DIM * 264 + 256 * 72 + 2 * BT * 72 + BT * 264 + BT * 72) * sizeof(__half) + 256 * sizeof(float);
        cudaFuncSetAttribute(fused_1pass_kernel<256, BT>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)smem);
        int slices = best_slices(K, batch_size / BT, 5);
        dim3 grid(slices, K);
        for (int s = 0; s < num_steps; ++s) {
            int step_idx = start_step + s;
            int b_start = (batch_size == N) ? 0 : ((step_idx % num_batches) * batch_size);
            int want_loss = (compute_final_loss && (s == num_steps - 1)) ? 1 : 0;
            if (want_loss) { cudaMemset(loss_mse, 0, K * sizeof(float)); cudaMemset(loss_l1, 0, K * sizeof(float)); }
            fused_1pass_kernel<256, BT><<<grid, 256, smem>>>(
                Y_h, W_h, D_h, b_f, lam_f, gW, gD, gb,
                want_loss ? loss_mse : nullptr, want_loss ? loss_l1 : nullptr,
                b_start, batch_size
            );
            b1_pow *= (double)beta1; b2_pow *= (double)beta2;
            float bc1 = (float)(1.0 - b1_pow), bc2 = (float)(1.0 - b2_pow);
            adam_wb_fp16_kernel<<<(total_W + 255) / 256, 256>>>(W_f, W_h, gW, m1W, m2W, total_W, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
            adam_wb_fp16_kernel<<<(total_b + 255) / 256, 256>>>(b_f, nullptr, gb, m1b, m2b, total_b, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
            adam_d_norm_fp16_kernel<<<(total_atoms * 32 + 255) / 256, 256>>>(D_f, D_h, gD, m1D, m2D, total_atoms, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
        }
    } else {
        if (n_chunk > batch_size) n_chunk = batch_size;
        const int M_chunks = M / 128;
        constexpr size_t fwd_smem = (256 * 72 + 2 * 128 * 72 + 256 * 136) * sizeof(__half) + 128 * sizeof(float);
        constexpr size_t bwd_smem = (64 * 136 + 128 * 72 + 4 * 128 * 72 + 128 * 136) * sizeof(__half) + 128 * sizeof(float);
        cudaFuncSetAttribute(fwd_m512_bt256_kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)fwd_smem);
        cudaFuncSetAttribute(bwd_m512_bt128_kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)bwd_smem);
        int fwd_tiles = n_chunk / 256;
        int bwd_tiles = n_chunk / 128;
        int slices = (M_chunks * K == 80 && bwd_tiles >= 27) ? 27 : best_slices(M_chunks * K, bwd_tiles, 4);
        dim3 fwd_grid(fwd_tiles, K);
        dim3 bwd_grid(M_chunks, K, slices);
        for (int s = 0; s < num_steps; ++s) {
            int step_idx = start_step + s;
            int b_start = (batch_size == N) ? 0 : ((step_idx % num_batches) * batch_size);
            int want_loss = (compute_final_loss && (s == num_steps - 1)) ? 1 : 0;
            if (want_loss) { cudaMemset(loss_mse, 0, K * sizeof(float)); cudaMemset(loss_l1, 0, K * sizeof(float)); }
            for (int off = 0; off < batch_size; off += n_chunk) {
                fwd_m512_bt256_kernel<<<fwd_grid, 256, fwd_smem>>>(
                    Y_h, W_h, D_h, b_f, R_chunk,
                    want_loss ? loss_mse : nullptr, want_loss ? loss_l1 : nullptr,
                    b_start + off, n_chunk, M
                );
                bwd_m512_bt128_kernel<<<bwd_grid, 256, bwd_smem>>>(
                    Y_h, R_chunk, W_h, D_h, b_f, lam_f, gW, gD, gb,
                    b_start + off, n_chunk, M
                );
            }
            b1_pow *= (double)beta1; b2_pow *= (double)beta2;
            float bc1 = (float)(1.0 - b1_pow), bc2 = (float)(1.0 - b2_pow);
            adam_wb_fp16_kernel<<<(total_W + 255) / 256, 256>>>(W_f, W_h, gW, m1W, m2W, total_W, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
            adam_wb_fp16_kernel<<<(total_b + 255) / 256, 256>>>(b_f, nullptr, gb, m1b, m2b, total_b, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
            adam_d_norm_fp16_kernel<<<(total_atoms * 32 + 255) / 256, 256>>>(D_f, D_h, gD, m1D, m2D, total_atoms, inv_scale, lr, beta1, beta2, eps, bc1, bc2);
        }
    }
}

void sae_sync_fast() { cudaDeviceSynchronize(); }
}
