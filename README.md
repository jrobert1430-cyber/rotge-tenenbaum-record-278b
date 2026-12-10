# New World-Record Counterexamples for Rotgé & Tenenbaum (2026, arXiv:2602.02349)

Standalone, zero-dependency **Lean 4.36.0 kernel-verified** record-low counterexamples to the integral box minimal-surface uniqueness conjecture (`Arxiv.«2602.02349».minimum_surface_box_unique`) in dimensions $k = 3$ and $k = 4$.

## Results

1. **Dimension $k = 3$ Record ($7.87 \times 10^8\times$ smaller than DOI-59 `2.19e20`, $1.266 \times 10^{18}\times$ smaller than PR `#8687` `3.52e29`):**
   - Volume: $N_3 = 278{,}129{,}550{,}930 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11^2 \cdot 29 \cdot 37 \cdot 101^2$ (`576` divisors)
   - Refinement matrix: $M = \begin{pmatrix} 101 & 11 & 5 \\ 2 & 101 & 37 \\ 29 & 7 & 33 \end{pmatrix}$
   - Tied global minimal boxes: $(5555, 6699, 7474)$ and $(5858, 6105, 7777)$
   - Common global minimum half-surface: $S_3 = 128{,}799{,}341$

2. **Dimension $k = 4$ Record ($7.27 \times 10^{11}\times$ smaller than prior $1.32 \times 10^{27}$):**
   - Volume: $N_4 = 1{,}813{,}682{,}801{,}614{,}530 = 6521 \cdot N_3$ (`1,152` divisors)
   - Tied global minimal 4-boxes: $(5555, 6521, 6699, 7474)$ and $(5858, 6105, 6521, 7777)$
   - Common global minimum half-surface: $S_4 = 1{,}118{,}030{,}053{,}591$

## Verification
```bash
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean RotgeTenenbaumRecord278B.lean
python3 verify.py
```
