# New World-Record Counterexamples for Rotgé & Tenenbaum (2026, arXiv:2602.02349)

[![Live Report](https://img.shields.io/badge/Live_Site-GitHub_Pages-38bdf8?style=flat-square&logo=github)](https://jrobert1430-cyber.github.io/rotge-tenenbaum-record-278b/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-v4.36.0_kernel_verified-4ade80?style=flat-square)](RotgeTenenbaumRecord278B.lean)
[![Axioms](https://img.shields.io/badge/Axioms-propext%2C_Classical.choice%2C_Quot.sound-a78bfa?style=flat-square)](RotgeTenenbaumRecord278B.lean)

Standalone, zero-dependency **Lean 4.36.0 kernel-verified** record-low counterexamples to the integral box minimal-surface uniqueness conjecture (`Arxiv.«2602.02349».minimum_surface_box_unique`) in dimensions $k = 3$ and $k = 4$.

> [!IMPORTANT]
> **Plain-English Bottom Line:** Does every positive integer $n$ have a unique $k$-dimensional integer box of volume $n$ with minimum surface area? **No.** In dimension $k = 3$, the volume $N_3 = 278{,}129{,}550{,}930$ admits two distinct optimal boxes—$(5555, 6699, 7474)$ and $(5858, 6105, 7777)$—tied at the global minimum half-surface $S_3 = 128{,}799{,}341$ ($7.87 \times 10^8\times$ smaller than DOI-59 `2.19e20` and $1.266 \times 10^{18}\times$ smaller than PR `#8687` `3.52e29`). Multiplying by the prime $6521$ lifts this directly to $k = 4$ at $N_4 = 1{,}813{,}682{,}801{,}614{,}530$ ($7.27 \times 10^{11}\times$ smaller than prior `1.32e27`). Both disproofs are machine-checked from scratch in pure Lean 4.36.0 with zero `sorry` and zero `native_decide`.

![Overview of Rotgé & Tenenbaum k=3 and k=4 record counterexamples and Lean 4.36.0 proof architecture](figures/overview.svg)

## Results

1. **Dimension `k = 3` Record** ($7.87 \times 10^8\times$ smaller than DOI-59 `2.19e20`, $1.266 \times 10^{18}\times$ smaller than PR `#8687` `3.52e29`):
   - Volume: $N_3 = 278{,}129{,}550{,}930 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11^2 \cdot 29 \cdot 37 \cdot 101^2$ (`576` divisors, `4,376` admissible boxes)
   - Refinement matrix:

     $$M = \begin{pmatrix} 101 & 11 & 5 \\ 2 & 101 & 37 \\ 29 & 7 & 33 \end{pmatrix}$$

   - Tied global minimal boxes: $(5555, 6699, 7474)$ (row products) and $(5858, 6105, 7777)$ (column products)
   - Common global minimum half-surface: $S_3 = \text{HS3} = 128{,}799{,}341$
   - Lean theorem: `RotgeTenenbaumRecord278B.disproof_rotge_tenenbaum_k3_record : ¬ UniqueMinBox3`

2. **Dimension `k = 4` Record** ($7.27 \times 10^{11}\times$ smaller than prior $1.32 \times 10^{27}$ / Hop 2's `1.32 × 10^27`):
   - Volume: $N_4 = 1{,}813{,}682{,}801{,}614{,}530 = 6521 \cdot N_3$ (`1,152` divisors, `68,779` admissible 4-boxes)
   - Tied global minimal 4-boxes: $(5555, 6521, 6699, 7474)$ and $(5858, 6105, 6521, 7777)$
   - Common global minimum half-surface: $S_4 = \text{HS4} = 1{,}118{,}030{,}053{,}591$
   - Lean theorem: `RotgeTenenbaumRecord278B.disproof_rotge_tenenbaum_k4_record : ¬ UniqueMinBox4`

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [RotgeTenenbaumRecord278B.lean](RotgeTenenbaumRecord278B.lean) | Standalone 592-line Lean 4.36.0 kernel proof (prime certificates, complete divisor enumeration, `k=3` exhaustive check, `k=4` prime-factor split + pure-`Nat` 3-variable AM-GM `am_gm3`) |
| [verify.py](verify.py) | Zero-dependency Python exhaustive verifier enumerating all `576` divisors / `4,376` boxes for $N_3$ and all `1,152` divisors / `68,779` boxes for $N_4$ |
| [figures/overview.svg](figures/overview.svg) | Dark-mode overview of volume reductions, refinement matrix $M$, tied minimizers, and Lean proof pipeline |
| [docs/index.html](docs/index.html) | Interactive GitHub Pages summary site |

## Assumptions, Verification & How to Challenge / Reproduce

- **Formal Definitions (`RotgeTenenbaumRecord278B.lean`):**
  - `IsAdmissible3 n a b c` requires $0 < a \le b \le c$ and $a \cdot b \cdot c = n$; `halfSurface3 a b c = a*b + b*c + c*a`.
  - `IsAdmissible4 n w x y z` requires $0 < w \le x \le y \le z$ and $w \cdot x \cdot y \cdot z = n$; `halfSurface4 a b c d = a*b*c + a*b*d + a*c*d + b*c*d`.
  - `UniqueMinBox3` and `UniqueMinBox4` state uniqueness of global minimizers for every $n \ge 1$.
- **Zero-Trust Axiom Footprint:** No Mathlib import, zero `sorry`, and zero `native_decide`. Both `disproof_rotge_tenenbaum_k3_record` and `disproof_rotge_tenenbaum_k4_record` print only `[propext, Classical.choice, Quot.sound]`.
- **Proof Strategy Highlights:**
  - For $k = 3$, primality certificates `p2`, `p3`, `p5`, `p7`, `p11`, `p29`, `p37`, `p101` (`isPrimeBound` proved by `decide`) certify that `allDivsN3` contains every divisor of $N_3$ (`dvd_N3_mem_allDivsN3`), and `checkAllBoxes3_true` exhaustively checks $\text{HS3} \le \text{halfSurface3}(x, y, z)$ in the Lean kernel.
  - For $k = 4$, `p6521` (`bound := 81`) forces $6521$ to divide one of the four edges (`lower_bound_all_boxes4`). When the cofactor $m = 1$, the bound reduces directly to `lower_bound_unsorted3` via $\text{HS4} = N_3 + 6521 \cdot \text{HS3}$; when $m = 2$ or $m \ge 3$, `lower_bound_4_with_prime_factor` closes the bound analytically using the pure-`Nat` 3-variable AM-GM lemma `am_gm3` ($27xyz \le (x+y+z)^3$).
- **Reproduce & Audit Locally:**

```bash
# 1. Verify the Lean 4.36.0 kernel proof and inspect #print axioms output
ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean RotgeTenenbaumRecord278B.lean

# 2. Independently enumerate all 4,376 (k=3) and 68,779 (k=4) boxes in Python
python3 verify.py

# 3. Audit for forbidden shortcuts (expected: zero matches)
grep -nE "sorry|native_decide|axiom " RotgeTenenbaumRecord278B.lean
```

- **How to Challenge / Falsify:**
  - Check that `IsAdmissible3`, `IsAdmissible4`, `halfSurface3`, `halfSurface4`, `UniqueMinBox3`, and `UniqueMinBox4` in `RotgeTenenbaumRecord278B.lean` match `Arxiv.«2602.02349».minimum_surface_box_unique`.
  - Confirm that `ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 lean RotgeTenenbaumRecord278B.lean` exits with code `0` and prints only `[propext, Classical.choice, Quot.sound]`.
  - Note: this repository proves `N3` and `N4` are *counterexamples* that beat prior benchmarks (`DOI-59`, `PR #8687`, `Hop 2`); it does not claim `N3` or `N4` are the *smallest possible* counterexamples across all positive integers.
