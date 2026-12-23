// *Prepared by Seinari's AI-assisted research group (Talya and Sara).*
#include <cuda_runtime.h>
#include <cuda_bf16.h>
#include <mma.h>
#include <stdint.h>
#include <math.h>
#include <stdio.h>
#include <type_traits>

using namespace nvcuda;

constexpr int N_DIM = 64;
constexpr int BT = 64;
constexpr int MT = 64;

template <typename T> __device__ __forceinline__ T from_float(float x);
template <> __device__ __forceinline__ float from_float<float>(float x) { return x; }
template <> __device__ __forceinline__ __nv_bfloat16 from_float<__nv_bfloat16>(float x) { return __float2bfloat16(x); }

template <typename T_in> struct WmmaTrait;
template <> struct WmmaTrait<float> {
    using WmmaType = wmma::precision::tf32;
    static constexpr int K_STEP = 8;
    static constexpr int LD = 68;
    static constexpr int VEC = 4;
};
template <> struct WmmaTrait<__nv_bfloat16> {
    using WmmaType = __nv_bfloat16;
    static constexpr int K_STEP = 16;
    static constexpr int LD = 72;
    static constexpr int VEC = 8;
};

template <typename T_in, typename Frag>
__device__ __forceinline__ void maybe_round_tf32(Frag& f) {
    if constexpr (std::is_same<T_in, float>::value) {
        #pragma unroll
        for (int t = 0; t < f.num_elements; ++t) f.x[t] = wmma::__float_to_tf32(f.x[t]);
    }
}

template <typename T_in>
__device__ __forceinline__ void load_64x64_vec(T_in* __restrict__ smem, const T_in* __restrict__ gmem, int tid) {
    constexpr int LD = WmmaTrait<T_in>::LD;
    constexpr int VEC = WmmaTrait<T_in>::VEC;
    constexpr int VEC_PER_ROW = 64 / VEC;
    constexpr int TOTAL_VEC = 64 * VEC_PER_ROW;
    const int4* g4 = reinterpret_cast<const int4*>(gmem);
    #pragma unroll
    for (int i = tid; i < TOTAL_VEC; i += 128) {
        int r = i / VEC_PER_ROW;
        int c_vec = i % VEC_PER_ROW;
        *reinterpret_cast<int4*>(&smem[r * LD + c_vec * VEC]) = g4[i];
    }
}

// Pass 1: Forward residual (4 warps = 128 threads, 2x2 grid of 32x32 tiles)
template <typename T_in>
__global__ void __launch_bounds__(128, 2) fwd_residual_kernel(
    const T_in* __restrict__ Y_in,
    const float* __restrict__ Y_f32,
    const T_in* __restrict__ W_in,
    const T_in* __restrict__ D_in,
    const float* __restrict__ b,
    T_in* __restrict__ R_chunk,
    float* __restrict__ loss_mse,
    float* __restrict__ loss_l1,
    int n_start, int n_chunk, int M_blks
) {
    using WT = typename WmmaTrait<T_in>::WmmaType;
    constexpr int K_STEP = WmmaTrait<T_in>::K_STEP;
    constexpr int LD = WmmaTrait<T_in>::LD;
    constexpr int LD_F = 68;

    extern __shared__ char smem_raw[];
    T_in* sY = reinterpret_cast<T_in*>(smem_raw);
    T_in* sW = sY + BT * LD;
    T_in* sC = sW + BT * LD;
    float* sTmp = reinterpret_cast<float*>(sC + BT * LD);

    const int tile_idx = blockIdx.x;
    const int k = blockIdx.y;
    const int tid = threadIdx.x;
    const int warp_id = tid >> 5;
    const int wy = (warp_id >> 1) * 32;
    const int wx = (warp_id & 1) * 32;

    const int row_base = n_start + tile_idx * BT;
    const T_in* Y_ptr = Y_in + (size_t)row_base * N_DIM;
    const float* Yf_ptr = Y_f32 + (size_t)row_base * N_DIM;

    load_64x64_vec<T_in>(sY, Y_ptr, tid);

    wmma::fragment<wmma::accumulator, 16, 16, K_STEP, float> r_acc[2][2];
    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < 2; ++j) wmma::fill_fragment(r_acc[i][j], 0.0f);

    float local_l1 = 0.0f;
    const int M = M_blks * MT;
    const T_in* W_k = W_in + (size_t)k * M_blks * (N_DIM * MT);
    const T_in* D_k = D_in + (size_t)k * M_blks * (MT * N_DIM);
    const float* b_k = b + (size_t)k * M;

    __syncthreads();

    for (int mb = 0; mb < M_blks; ++mb) {
        const T_in* W_sub = W_k + (size_t)mb * (N_DIM * MT);
        const T_in* D_sub = D_k + (size_t)mb * (MT * N_DIM);
        const float* b_sub = b_k + mb * MT;

        load_64x64_vec<T_in>(sW, W_sub, tid);
        __syncthreads();

        wmma::fragment<wmma::accumulator, 16, 16, K_STEP, float> c_acc[2][2];
        #pragma unroll
        for (int i = 0; i < 2; ++i)
            #pragma unroll
            for (int j = 0; j < 2; ++j) wmma::fill_fragment(c_acc[i][j], 0.0f);

        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += K_STEP) {
            wmma::fragment<wmma::matrix_a, 16, 16, K_STEP, WT, wmma::row_major> af[2];
            wmma::fragment<wmma::matrix_b, 16, 16, K_STEP, WT, wmma::row_major> bf[2];
            wmma::load_matrix_sync(af[0], &sY[(wy + 0) * LD + kk], LD);
            wmma::load_matrix_sync(af[1], &sY[(wy + 16) * LD + kk], LD);
            wmma::load_matrix_sync(bf[0], &sW[kk * LD + (wx + 0)], LD);
            wmma::load_matrix_sync(bf[1], &sW[kk * LD + (wx + 16)], LD);
            maybe_round_tf32<T_in>(af[0]); maybe_round_tf32<T_in>(af[1]);
            maybe_round_tf32<T_in>(bf[0]); maybe_round_tf32<T_in>(bf[1]);
            #pragma unroll
            for (int i = 0; i < 2; ++i)
                #pragma unroll
                for (int j = 0; j < 2; ++j) wmma::mma_sync(c_acc[i][j], af[i], bf[j], c_acc[i][j]);
        }
        #pragma unroll
        for (int i = 0; i < 2; ++i)
            #pragma unroll
            for (int j = 0; j < 2; ++j)
                wmma::store_matrix_sync(&sTmp[(wy + i * 16) * LD_F + (wx + j * 16)], c_acc[i][j], LD_F, wmma::mem_row_major);
        __syncthreads();

        int col = tid & 63, half = tid >> 6;
        float bv = b_sub[col];
        #pragma unroll
        for (int r = half; r < BT; r += 2) {
            float val = sTmp[r * LD_F + col] + bv;
            val = val > 0.0f ? val : 0.0f;
            sC[r * LD + col] = from_float<T_in>(val);
            if (loss_l1) local_l1 += val;
        }
        load_64x64_vec<T_in>(sW, D_sub, tid);
        __syncthreads();

        #pragma unroll
        for (int kk = 0; kk < MT; kk += K_STEP) {
            wmma::fragment<wmma::matrix_a, 16, 16, K_STEP, WT, wmma::row_major> af[2];
            wmma::fragment<wmma::matrix_b, 16, 16, K_STEP, WT, wmma::row_major> bf[2];
            wmma::load_matrix_sync(af[0], &sC[(wy + 0) * LD + kk], LD);
            wmma::load_matrix_sync(af[1], &sC[(wy + 16) * LD + kk], LD);
            wmma::load_matrix_sync(bf[0], &sW[kk * LD + (wx + 0)], LD);
            wmma::load_matrix_sync(bf[1], &sW[kk * LD + (wx + 16)], LD);
            maybe_round_tf32<T_in>(af[0]); maybe_round_tf32<T_in>(af[1]);
            maybe_round_tf32<T_in>(bf[0]); maybe_round_tf32<T_in>(bf[1]);
            #pragma unroll
            for (int i = 0; i < 2; ++i)
                #pragma unroll
                for (int j = 0; j < 2; ++j) wmma::mma_sync(r_acc[i][j], af[i], bf[j], r_acc[i][j]);
        }
        __syncthreads();
    }

    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < 2; ++j)
            wmma::store_matrix_sync(&sTmp[(wy + i * 16) * LD_F + (wx + j * 16)], r_acc[i][j], LD_F, wmma::mem_row_major);
    __syncthreads();

    T_in* R_out = R_chunk + ((size_t)k * n_chunk + (size_t)tile_idx * BT) * N_DIM;
    float local_mse = 0.0f;
    #pragma unroll
    for (int idx = tid; idx < BT * N_DIM; idx += 128) {
        int r = idx >> 6, c = idx & 63;
        float diff = sTmp[r * LD_F + c] - Yf_ptr[idx];
        R_out[idx] = from_float<T_in>(diff);
        if (loss_mse) local_mse += 0.5f * diff * diff;
    }
    if (loss_mse) {
        for (int off = 16; off > 0; off >>= 1) {
            local_mse += __shfl_down_sync(0xffffffff, local_mse, off);
            local_l1 += __shfl_down_sync(0xffffffff, local_l1, off);
        }
        if ((tid & 31) == 0) {
            atomicAdd(&loss_mse[k], local_mse);
            atomicAdd(&loss_l1[k], local_l1);
        }
    }
}

// Pass 2: Backward gradient (4 warps = 128 threads, 2x2 grid of 32x32 tiles)
template <typename T_in>
__global__ void __launch_bounds__(128, 2) bwd_grad_kernel(
    const T_in* __restrict__ Y_in,
    const T_in* __restrict__ R_chunk,
    const T_in* __restrict__ W_in,
    const T_in* __restrict__ D_in,
    const float* __restrict__ b,
    const float* __restrict__ lam,
    float* __restrict__ gW,
    float* __restrict__ gD,
    float* __restrict__ gb,
    int n_start, int n_chunk, int M_blks
) {
    using WT = typename WmmaTrait<T_in>::WmmaType;
    constexpr int K_STEP = WmmaTrait<T_in>::K_STEP;
    constexpr int LD = WmmaTrait<T_in>::LD;
    constexpr int LD_F = 68;

    extern __shared__ char smem_raw[];
    T_in* sW = reinterpret_cast<T_in*>(smem_raw);
    T_in* sD = sW + N_DIM * LD;
    T_in* sY = sD + MT * LD;
    T_in* sR = sY + BT * LD;
    T_in* sC = sR + BT * LD;
    float* sTmp = reinterpret_cast<float*>(sC + BT * LD);
    float* sb = sTmp + BT * LD_F;

    const int mb = blockIdx.x, k = blockIdx.y, slice_id = blockIdx.z, num_slices = gridDim.z;
    const int tid = threadIdx.x, warp_id = tid >> 5;
    const int wy = (warp_id >> 1) * 32, wx = (warp_id & 1) * 32;
    const int col = tid & 63, half = tid >> 6;
    const int M = M_blks * MT;
    const float lam_k = lam[k];

    const T_in* W_sub = W_in + ((size_t)k * M_blks + mb) * (N_DIM * MT);
    const T_in* D_sub = D_in + ((size_t)k * M_blks + mb) * (MT * N_DIM);
    const float* b_sub = b + (size_t)k * M + mb * MT;

    load_64x64_vec<T_in>(sW, W_sub, tid);
    load_64x64_vec<T_in>(sD, D_sub, tid);
    if (tid < MT) sb[tid] = b_sub[tid];

    wmma::fragment<wmma::accumulator, 16, 16, K_STEP, float> gd_acc[2][2], gw_acc[2][2];
    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < 2; ++j) {
            wmma::fill_fragment(gd_acc[i][j], 0.0f);
            wmma::fill_fragment(gw_acc[i][j], 0.0f);
        }

    float gb_acc = 0.0f;
    const int total_tiles = n_chunk / BT;
    const int tiles_per_slice = total_tiles / num_slices;
    const int t_begin = slice_id * tiles_per_slice;
    const int t_end = (slice_id == num_slices - 1) ? total_tiles : (t_begin + tiles_per_slice);

    __syncthreads();
    const float bv = sb[col];

    for (int t = t_begin; t < t_end; ++t) {
        const T_in* Y_ptr = Y_in + (size_t)(n_start + t * BT) * N_DIM;
        const T_in* R_ptr = R_chunk + ((size_t)k * n_chunk + (size_t)t * BT) * N_DIM;
        load_64x64_vec<T_in>(sY, Y_ptr, tid);
        load_64x64_vec<T_in>(sR, R_ptr, tid);
        __syncthreads();

        wmma::fragment<wmma::accumulator, 16, 16, K_STEP, float> c_acc[2][2];
        #pragma unroll
        for (int i = 0; i < 2; ++i)
            #pragma unroll
            for (int j = 0; j < 2; ++j) wmma::fill_fragment(c_acc[i][j], 0.0f);
        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += K_STEP) {
            wmma::fragment<wmma::matrix_a, 16, 16, K_STEP, WT, wmma::row_major> af[2];
            wmma::fragment<wmma::matrix_b, 16, 16, K_STEP, WT, wmma::row_major> bf[2];
            wmma::load_matrix_sync(af[0], &sY[(wy + 0) * LD + kk], LD);
            wmma::load_matrix_sync(af[1], &sY[(wy + 16) * LD + kk], LD);
            wmma::load_matrix_sync(bf[0], &sW[kk * LD + (wx + 0)], LD);
            wmma::load_matrix_sync(bf[1], &sW[kk * LD + (wx + 16)], LD);
            maybe_round_tf32<T_in>(af[0]); maybe_round_tf32<T_in>(af[1]);
            maybe_round_tf32<T_in>(bf[0]); maybe_round_tf32<T_in>(bf[1]);
            #pragma unroll
            for (int i = 0; i < 2; ++i)
                #pragma unroll
                for (int j = 0; j < 2; ++j) wmma::mma_sync(c_acc[i][j], af[i], bf[j], c_acc[i][j]);
        }
        #pragma unroll
        for (int i = 0; i < 2; ++i)
            #pragma unroll
            for (int j = 0; j < 2; ++j)
                wmma::store_matrix_sync(&sTmp[(wy + i * 16) * LD_F + (wx + j * 16)], c_acc[i][j], LD_F, wmma::mem_row_major);
        __syncthreads();

        uint32_t mask_bits = 0u;
        const int r0 = half * 32;
        #pragma unroll
        for (int dr = 0; dr < 32; ++dr) {
            int r = r0 + dr;
            float val = sTmp[r * LD_F + col] + bv;
            if (val > 0.0f) { mask_bits |= (1u << dr); sC[r * LD + col] = from_float<T_in>(val); }
            else { sC[r * LD + col] = from_float<T_in>(0.0f); }
        }
        __syncthreads();

        #pragma unroll
        for (int kk = 0; kk < BT; kk += K_STEP) {
            wmma::fragment<wmma::matrix_a, 16, 16, K_STEP, WT, wmma::col_major> af[2];
            wmma::fragment<wmma::matrix_b, 16, 16, K_STEP, WT, wmma::row_major> bf[2];
            wmma::load_matrix_sync(af[0], &sC[kk * LD + (wy + 0)], LD);
            wmma::load_matrix_sync(af[1], &sC[kk * LD + (wy + 16)], LD);
            wmma::load_matrix_sync(bf[0], &sR[kk * LD + (wx + 0)], LD);
            wmma::load_matrix_sync(bf[1], &sR[kk * LD + (wx + 16)], LD);
            maybe_round_tf32<T_in>(af[0]); maybe_round_tf32<T_in>(af[1]);
            maybe_round_tf32<T_in>(bf[0]); maybe_round_tf32<T_in>(bf[1]);
            #pragma unroll
            for (int i = 0; i < 2; ++i)
                #pragma unroll
                for (int j = 0; j < 2; ++j) wmma::mma_sync(gd_acc[i][j], af[i], bf[j], gd_acc[i][j]);
        }

        #pragma unroll
        for (int i = 0; i < 2; ++i)
            #pragma unroll
            for (int j = 0; j < 2; ++j) wmma::fill_fragment(c_acc[i][j], 0.0f);
        #pragma unroll
        for (int kk = 0; kk < N_DIM; kk += K_STEP) {
            wmma::fragment<wmma::matrix_a, 16, 16, K_STEP, WT, wmma::row_major> af[2];
            wmma::fragment<wmma::matrix_b, 16, 16, K_STEP, WT, wmma::col_major> bf[2];
            wmma::load_matrix_sync(af[0], &sR[(wy + 0) * LD + kk], LD);
            wmma::load_matrix_sync(af[1], &sR[(wy + 16) * LD + kk], LD);
            wmma::load_matrix_sync(bf[0], &sD[(wx + 0) * LD + kk], LD);
            wmma::load_matrix_sync(bf[1], &sD[(wx + 16) * LD + kk], LD);
            maybe_round_tf32<T_in>(af[0]); maybe_round_tf32<T_in>(af[1]);
            maybe_round_tf32<T_in>(bf[0]); maybe_round_tf32<T_in>(bf[1]);
            #pragma unroll
            for (int i = 0; i < 2; ++i)
                #pragma unroll
                for (int j = 0; j < 2; ++j) wmma::mma_sync(c_acc[i][j], af[i], bf[j], c_acc[i][j]);
        }
        #pragma unroll
        for (int i = 0; i < 2; ++i)
            #pragma unroll
            for (int j = 0; j < 2; ++j)
                wmma::store_matrix_sync(&sTmp[(wy + i * 16) * LD_F + (wx + j * 16)], c_acc[i][j], LD_F, wmma::mem_row_major);
        __syncthreads();

        #pragma unroll
        for (int dr = 0; dr < 32; ++dr) {
            int r = r0 + dr;
            float v = ((mask_bits >> dr) & 1u) ? (sTmp[r * LD_F + col] + lam_k) : 0.0f;
            sC[r * LD + col] = from_float<T_in>(v);
            gb_acc += v;
        }
        __syncthreads();

        #pragma unroll
        for (int kk = 0; kk < BT; kk += K_STEP) {
            wmma::fragment<wmma::matrix_a, 16, 16, K_STEP, WT, wmma::col_major> af[2];
            wmma::fragment<wmma::matrix_b, 16, 16, K_STEP, WT, wmma::row_major> bf[2];
            wmma::load_matrix_sync(af[0], &sY[kk * LD + (wy + 0)], LD);
            wmma::load_matrix_sync(af[1], &sY[kk * LD + (wy + 16)], LD);
            wmma::load_matrix_sync(bf[0], &sC[kk * LD + (wx + 0)], LD);
            wmma::load_matrix_sync(bf[1], &sC[kk * LD + (wx + 16)], LD);
            maybe_round_tf32<T_in>(af[0]); maybe_round_tf32<T_in>(af[1]);
            maybe_round_tf32<T_in>(bf[0]); maybe_round_tf32<T_in>(bf[1]);
            #pragma unroll
            for (int i = 0; i < 2; ++i)
                #pragma unroll
                for (int j = 0; j < 2; ++j) wmma::mma_sync(gw_acc[i][j], af[i], bf[j], gw_acc[i][j]);
        }
        __syncthreads();
    }

    float* gD_out = gD + ((size_t)k * M_blks + mb) * (MT * N_DIM);
    float* gW_out = gW + ((size_t)k * M_blks + mb) * (N_DIM * MT);
    float* gb_out = gb + (size_t)k * M + mb * MT;

    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < 2; ++j)
            wmma::store_matrix_sync(&sTmp[(wy + i * 16) * LD_F + (wx + j * 16)], gd_acc[i][j], LD_F, wmma::mem_row_major);
    __syncthreads();
    #pragma unroll
    for (int idx = tid; idx < MT * N_DIM; idx += 128) atomicAdd(&gD_out[idx], sTmp[(idx >> 6) * LD_F + (idx & 63)]);
    __syncthreads();

    #pragma unroll
    for (int i = 0; i < 2; ++i)
        #pragma unroll
        for (int j = 0; j < 2; ++j)
            wmma::store_matrix_sync(&sTmp[(wy + i * 16) * LD_F + (wx + j * 16)], gw_acc[i][j], LD_F, wmma::mem_row_major);
    __syncthreads();
    #pragma unroll
    for (int idx = tid; idx < N_DIM * MT; idx += 128) atomicAdd(&gW_out[idx], sTmp[(idx >> 6) * LD_F + (idx & 63)]);
    if (half == 1) sb[col] = gb_acc;
    __syncthreads();
    if (half == 0) atomicAdd(&gb_out[col], gb_acc + sb[col]);
}

template <typename T_in>
__global__ void adam_wb_kernel(
    float* __restrict__ p, T_in* __restrict__ p_in,
    float* __restrict__ g, float* __restrict__ m1, float* __restrict__ m2,
    int total, float inv_N, float lr, float beta1, float beta2, float eps, float bc1, float bc2
) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= total) return;
    float grad = g[i] * inv_N; g[i] = 0.0f;
    float v1 = beta1 * m1[i] + (1.0f - beta1) * grad;
    float v2 = beta2 * m2[i] + (1.0f - beta2) * grad * grad;
    m1[i] = v1; m2[i] = v2;
    float nv = p[i] - lr * (v1 / bc1) / (sqrtf(v2 / bc2) + eps);
    p[i] = nv;
    if (p_in) p_in[i] = from_float<T_in>(nv);
}

template <typename T_in>
__global__ void adam_d_norm_kernel(
    float* __restrict__ D, T_in* __restrict__ D_in,
    float* __restrict__ gD, float* __restrict__ m1, float* __restrict__ m2,
    int total_atoms, float inv_N, float lr, float beta1, float beta2, float eps, float bc1, float bc2
) {
    int atom = (blockIdx.x * blockDim.x + threadIdx.x) >> 5;
    if (atom >= total_atoms) return;
    int lane = threadIdx.x & 31;
    int base = atom * N_DIM;
    int i0 = base + lane, i1 = base + lane + 32;
    float g0 = gD[i0] * inv_N; gD[i0] = 0.0f;
    float g1 = gD[i1] * inv_N; gD[i1] = 0.0f;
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
    if (D_in) { D_in[i0] = from_float<T_in>(d0); D_in[i1] = from_float<T_in>(d1); }
}

// Supports both full-batch (batch_size == N) and cyclic contiguous minibatch (batch_size < N)!
template <typename T_in>
static void run_steps_impl(
    const float* Y_f32, const T_in* Y_in,
    float* W_f32, T_in* W_in, float* D_f32, T_in* D_in, float* b_f32, const float* lam,
    float* gW, float* gD, float* gb,
    float* m1W, float* m2W, float* m1D, float* m2D, float* m1b, float* m2b,
    T_in* R_chunk, float* loss_mse, float* loss_l1,
    int N, int M, int K, int start_step, int num_steps, int batch_size, int n_chunk,
    float lr, float beta1, float beta2, float eps, int compute_final_loss
) {
    const int M_blks = M / MT;
    const int total_W = K * M * N_DIM, total_b = K * M, total_atoms = K * M;
    const float inv_B = 1.0f / (float)batch_size;
    if (n_chunk > batch_size) n_chunk = batch_size;

    constexpr int LD = WmmaTrait<T_in>::LD;
    constexpr int LD_F = 68;
    const size_t fwd_smem = 3 * BT * LD * sizeof(T_in) + BT * LD_F * sizeof(float);
    const size_t bwd_smem = 5 * BT * LD * sizeof(T_in) + BT * LD_F * sizeof(float) + MT * sizeof(float);

    cudaFuncSetAttribute(fwd_residual_kernel<T_in>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)fwd_smem);
    cudaFuncSetAttribute(bwd_grad_kernel<T_in>, cudaFuncAttributeMaxDynamicSharedMemorySize, (int)bwd_smem);

    int tiles_per_chunk = n_chunk / BT;
    int slices = 1;
    while (slices * M_blks * K < 432 && (tiles_per_chunk % (slices * 2) == 0)) slices *= 2;

    dim3 fwd_grid(tiles_per_chunk, K);
    dim3 bwd_grid(M_blks, K, slices);

    double b1_pow = pow((double)beta1, (double)start_step);
    double b2_pow = pow((double)beta2, (double)start_step);
    const int num_batches = N / batch_size;

    for (int s = 0; s < num_steps; ++s) {
        int step_idx = start_step + s;
        int b_start = (batch_size == N) ? 0 : ((step_idx % num_batches) * batch_size);
        int want_loss = (compute_final_loss && (s == num_steps - 1)) ? 1 : 0;
        if (want_loss) {
            cudaMemset(loss_mse, 0, K * sizeof(float));
            cudaMemset(loss_l1, 0, K * sizeof(float));
        }
        for (int off = 0; off < batch_size; off += n_chunk) {
            fwd_residual_kernel<T_in><<<fwd_grid, 128, fwd_smem>>>(
                Y_in, Y_f32, W_in, D_in, b_f32, R_chunk,
                want_loss ? loss_mse : nullptr, want_loss ? loss_l1 : nullptr,
                b_start + off, n_chunk, M_blks
            );
            bwd_grad_kernel<T_in><<<bwd_grid, 128, bwd_smem>>>(
                Y_in, R_chunk, W_in, D_in, b_f32, lam,
                gW, gD, gb, b_start + off, n_chunk, M_blks
            );
        }
        b1_pow *= (double)beta1;
        b2_pow *= (double)beta2;
        float bc1 = (float)(1.0 - b1_pow);
        float bc2 = (float)(1.0 - b2_pow);
        T_in* w_cast = std::is_same<T_in, float>::value ? nullptr : W_in;
        T_in* d_cast = std::is_same<T_in, float>::value ? nullptr : D_in;
        adam_wb_kernel<T_in><<<(total_W + 255) / 256, 256>>>(W_f32, w_cast, gW, m1W, m2W, total_W, inv_B, lr, beta1, beta2, eps, bc1, bc2);
        adam_wb_kernel<T_in><<<(total_b + 255) / 256, 256>>>(b_f32, nullptr, gb, m1b, m2b, total_b, inv_B, lr, beta1, beta2, eps, bc1, bc2);
        adam_d_norm_kernel<T_in><<<(total_atoms * 32 + 255) / 256, 256>>>(D_f32, d_cast, gD, m1D, m2D, total_atoms, inv_B, lr, beta1, beta2, eps, bc1, bc2);
    }
}

extern "C" {
void sae_run_tf32(
    const float* Y_f32, float* W_f32, float* D_f32, float* b_f32, const float* lam,
    float* gW, float* gD, float* gb, float* m1W, float* m2W, float* m1D, float* m2D, float* m1b, float* m2b,
    float* R_chunk, float* loss_mse, float* loss_l1,
    int N, int M, int K, int start_step, int num_steps, int batch_size, int n_chunk,
    float lr, float beta1, float beta2, float eps, int compute_final_loss
) {
    run_steps_impl<float>(Y_f32, Y_f32, W_f32, W_f32, D_f32, D_f32, b_f32, lam,
        gW, gD, gb, m1W, m2W, m1D, m2D, m1b, m2b, R_chunk, loss_mse, loss_l1,
        N, M, K, start_step, num_steps, batch_size, n_chunk, lr, beta1, beta2, eps, compute_final_loss);
}

void sae_run_bf16(
    const float* Y_f32, const __nv_bfloat16* Y_bf16,
    float* W_f32, __nv_bfloat16* W_bf16, float* D_f32, __nv_bfloat16* D_bf16, float* b_f32, const float* lam,
    float* gW, float* gD, float* gb, float* m1W, float* m2W, float* m1D, float* m2D, float* m1b, float* m2b,
    __nv_bfloat16* R_chunk, float* loss_mse, float* loss_l1,
    int N, int M, int K, int start_step, int num_steps, int batch_size, int n_chunk,
    float lr, float beta1, float beta2, float eps, int compute_final_loss
) {
    run_steps_impl<__nv_bfloat16>(Y_f32, Y_bf16, W_f32, W_bf16, D_f32, D_bf16, b_f32, lam,
        gW, gD, gb, m1W, m2W, m1D, m2D, m1b, m2b, R_chunk, loss_mse, loss_l1,
        N, M, K, start_step, num_steps, batch_size, n_chunk, lr, beta1, beta2, eps, compute_final_loss);
}

void sae_sync() { cudaDeviceSynchronize(); }
}
