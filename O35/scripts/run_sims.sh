#!/bin/bash
# Regenerate the importance-sampled simulation outputs (z = 0.1).
# Run from the repository root:  bash O35/scripts/run_sims.sh [OUTDIR]
# OUTDIR defaults to O35/data_rerun (so the committed O35/data is not overwritten).
# Set QUICK=1 for a reduced rerun (1/10 of the samples, ~10x faster, noisier).
# Full rerun: one CPU core ~ 4 min total (runs sequentially); see README.
set -e
out=${1:-O35/data_rerun}; mkdir -p "$out"
cc -O2 -o "$out/pins" O35/scripts/pins.c -lm
k=1; [ -n "$QUICK" ] && k=10
P="$out/pins"
# adaptive pin scheme, pooled over 6 seeds per dimension
for s in 51 52 53 54 55; do $P 3 0.1 1 450 $((8000/k)) $s 0.75 > "$out/seed_d3_adapt_$s.txt"; done
$P 3 0.1 1 450 $((6000/k)) 32 0.75 > "$out/long_d3_adapt_a075.txt"
for s in 61 62 63 64 65; do $P 2 0.1 1 400 $((10000/k)) $s 0.6667 > "$out/seed_d2_adapt_$s.txt"; done
$P 2 0.1 1 400 $((8000/k)) 31 0.6667 > "$out/long_d2_adapt_a067.txt"
# fixed (round-robin) schedule
$P 3 0.1 0 450 $((6000/k)) 33 0.5 > "$out/long_d3_rr_a05.txt"
$P 2 0.1 0 400 $((8000/k)) 34 0.5 > "$out/long_d2_rr_a05.txt"
rm -f "$out/pins"
echo "wrote $out"
