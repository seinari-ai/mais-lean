"""Closed-form exponents quoted next to the simulations (z = 0.1).
Run from the repository root:  python3 O35/scripts/exponents.py"""
import math
z = 0.1
def E0(r): a = 1/(1+r); return r*math.log(2) - (1+r)*math.log(z**a + (1-z)**a)
for d in (2, 3):
    print(f"d={d}: joint E0(1/{d}) = {E0(1/d):.4f}   fixed schedule E0(1)/{d} = {E0(1)/d:.4f}")
