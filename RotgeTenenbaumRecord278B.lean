/-
  Standalone Lean 4.36.0 Kernel-Verified New World-Record Counterexamples
  for Rotgé & Tenenbaum (2026) (arXiv:2602.02349 / `minimum_surface_box_unique`):

  1. Dimension k = 3 Record (7.87 × 10^8 × smaller than DOI-59; 1.26 × 10^18 × smaller than PR #8687):
       N3 = 278129550930 = 2 * 3 * 5 * 7 * 11^2 * 29 * 37 * 101^2   (576 divisors)
       Box 1 = (5555, 6699, 7474)
       Box 2 = (5858, 6105, 7777)
       Global minimum half-surface HS3 = 128799341

  2. Dimension k = 4 Record (7.27 × 10^11 × smaller than Hop 2's 1.32 × 10^27):
       N4 = 1813682801614530 = 6521 * N3                            (1152 divisors)
       Box 1 = (5555, 6521, 6699, 7474)
       Box 2 = (5858, 6105, 6521, 7777)
       Global minimum half-surface HS4 = 1118030053591

  Zero `sorry`, zero `native_decide`, standard axioms only (`[propext, Classical.choice, Quot.sound]`).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 200000

namespace RotgeTenenbaumRecord278B

/-! ## Section 1: Problem Definitions (k = 3 and k = 4) -/

def halfSurface3 (a b c : Nat) : Nat := a * b + b * c + c * a

def IsAdmissible3 (n a b c : Nat) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ a * b * c = n

def IsMinimizer3 (n a b c : Nat) : Prop :=
  IsAdmissible3 n a b c ∧
    ∀ x y z : Nat, IsAdmissible3 n x y z → halfSurface3 a b c ≤ halfSurface3 x y z

def UniqueMinBox3 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∀ a₁ b₁ c₁ a₂ b₂ c₂ : Nat,
      IsMinimizer3 n a₁ b₁ c₁ → IsMinimizer3 n a₂ b₂ c₂ →
        a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂

def halfSurface4 (a b c d : Nat) : Nat :=
  a * b * c + a * b * d + a * c * d + b * c * d

def IsAdmissible4 (n a b c d : Nat) : Prop :=
  0 < a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ d ∧ a * b * c * d = n

def IsMinimizer4 (n a b c d : Nat) : Prop :=
  IsAdmissible4 n a b c d ∧
    ∀ w x y z : Nat, IsAdmissible4 n w x y z → halfSurface4 a b c d ≤ halfSurface4 w x y z

def UniqueMinBox4 : Prop :=
  ∀ n : Nat, 1 ≤ n →
    ∀ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Nat,
      IsMinimizer4 n a₁ b₁ c₁ d₁ → IsMinimizer4 n a₂ b₂ c₂ d₂ →
        a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂

/-! ## Section 2: Standalone Primality & Complete Divisor Enumeration -/

def noDivBelow (p : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => (p % (d + 2) != 0) && noDivBelow p (d + 1)

def isPrimeBound (p bound : Nat) : Bool :=
  (p ≥ 2) && (bound * bound ≥ p) && (bound < p) && noDivBelow p bound

theorem noDivBelow_sound {p k d : Nat} (h : noDivBelow p k = true)
    (hd2 : 2 ≤ d) (hdk : d ≤ k) : p % d ≠ 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [noDivBelow, Bool.and_eq_true, bne_iff_ne] at h
      by_cases heq : d = k' + 2
      · rw [heq]; exact h.1
      · exact ih h.2 (by omega)

theorem prime_of_isPrimeBound {p bound : Nat} (hp : isPrimeBound p bound = true) :
    2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p := by
  simp only [isPrimeBound, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hp2, hsq⟩, hlt⟩, hnd⟩ := hp
  refine ⟨hp2, fun d ⟨q, hq⟩ => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; simp at hq; omega
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdp : d = p
  · exact Or.inr hdp
  have hq0 : q ≠ 0 := by intro h0; subst h0; simp at hq; omega
  have hq1 : q ≠ 1 := by intro h1; subst h1; simp at hq; exact hdp hq.symm
  have hd_ge2 : 2 ≤ d := by omega
  have hq_ge2 : 2 ≤ q := by omega
  by_cases hdb : d ≤ bound
  · have hmod : p % d = 0 := by rw [hq]; exact Nat.mul_mod_right d q
    exact absurd hmod (noDivBelow_sound hnd hd_ge2 hdb)
  · have hqb : q ≤ bound := Nat.le_of_not_lt fun hgt => by
      have h1 : bound + 1 ≤ d := by omega
      have h2 : bound + 1 ≤ q := by omega
      have hmul : (bound + 1) * (bound + 1) ≤ d * q := Nat.mul_le_mul h1 h2
      have hgt_sq : bound * bound < (bound + 1) * (bound + 1) := by
        have : (bound + 1) * (bound + 1) = bound * bound + 2 * bound + 1 := by
          rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
        omega
      omega
    have hmod : p % q = 0 := by rw [hq, Nat.mul_comm]; exact Nat.mul_mod_right q d
    exact absurd hmod (noDivBelow_sound hnd hq_ge2 hqb)

theorem prime_dvd_mul {p a b : Nat} (hp : 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  have hg := hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a)
  rcases hg with h1 | h2
  · right
    have hcop : Nat.Coprime p a := h1
    exact hcop.dvd_of_dvd_mul_left h
  · left
    rw [← h2]
    exact Nat.gcd_dvd_right p a

theorem dvd_prime_mul {p m d : Nat} (hp : 2 ≤ p ∧ ∀ x, x ∣ p → x = 1 ∨ x = p)
    (h : d ∣ p * m) : d ∣ m ∨ ∃ d', d = p * d' ∧ d' ∣ m := by
  obtain ⟨k, hk⟩ := h
  have hpk : p ∣ d * k := ⟨m, hk.symm⟩
  rcases prime_dvd_mul hp hpk with ⟨d', hd'⟩ | ⟨k', hk'⟩
  · right
    refine ⟨d', hd', ⟨k, ?_⟩⟩
    have hp0 : 0 < p := by omega
    have : p * m = p * (d' * k) := by rw [hk, hd', Nat.mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  · left
    refine ⟨k', ?_⟩
    have hp0 : 0 < p := by omega
    have : p * m = p * (d * k') := by rw [hk, hk', Nat.mul_left_comm]
    exact Nat.eq_of_mul_eq_mul_left hp0 this

def mulDivs (p : Nat) (ds : List Nat) : List Nat :=
  ds ++ ds.map (p * ·)

def mulSqDivs (p : Nat) (ds : List Nat) : List Nat :=
  ds ++ ds.map (p * ·) ++ ds.map (p * p * ·)

theorem mem_mulDivs_of_dvd {p m d : Nat} {ds : List Nat}
    (hp : 2 ≤ p ∧ ∀ x, x ∣ p → x = 1 ∨ x = p)
    (hds : ∀ x, x ∣ m → x ∈ ds) (hd : d ∣ p * m) : d ∈ mulDivs p ds := by
  rw [mulDivs, List.mem_append]
  rcases dvd_prime_mul hp hd with hm | ⟨d', rfl, hm⟩
  · exact Or.inl (hds d hm)
  · exact Or.inr (List.mem_map.mpr ⟨d', hds d' hm, rfl⟩)

theorem mem_mulSqDivs_of_dvd {p m d : Nat} {ds : List Nat}
    (hp : 2 ≤ p ∧ ∀ x, x ∣ p → x = 1 ∨ x = p)
    (hds : ∀ x, x ∣ m → x ∈ ds) (hd : d ∣ p * (p * m)) : d ∈ mulSqDivs p ds := by
  simp only [mulSqDivs, List.mem_append]
  rcases dvd_prime_mul hp hd with h1 | ⟨d1, rfl, h1⟩
  · rcases dvd_prime_mul hp h1 with h2 | ⟨d2, rfl, h2⟩
    · exact Or.inl (Or.inl (hds d h2))
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨d2, hds d2 h2, rfl⟩))
  · rcases dvd_prime_mul hp h1 with h2 | ⟨d2, rfl, h2⟩
    · exact Or.inl (Or.inr (List.mem_map.mpr ⟨d1, hds d1 h2, rfl⟩))
    · exact Or.inr (List.mem_map.mpr ⟨d2, hds d2 h2, by rw [Nat.mul_assoc]⟩)

/-! ## Section 3: Prime Certificates & Complete Divisor Lists -/

theorem p2    : 2 ≤ 2    ∧ ∀ d, d ∣ 2    → d = 1 ∨ d = 2    := by
  refine ⟨by omega, fun d ⟨q, hq⟩ => ?_⟩
  by_cases h0 : d = 0
  · subst h0; simp at hq
  by_cases h1 : d = 1
  · exact Or.inl h1
  by_cases h2 : d = 2
  · exact Or.inr h2
  have : 3 ≤ d := by omega
  have hq0 : 1 ≤ q := by
    by_cases hz : q = 0
    · subst hz; simp at hq
    · omega
  have : 3 * 1 ≤ d * q := Nat.mul_le_mul this hq0
  omega

theorem p3    : 2 ≤ 3    ∧ ∀ d, d ∣ 3    → d = 1 ∨ d = 3    := prime_of_isPrimeBound (bound := 2)  (by decide)
theorem p5    : 2 ≤ 5    ∧ ∀ d, d ∣ 5    → d = 1 ∨ d = 5    := prime_of_isPrimeBound (bound := 3)  (by decide)
theorem p7    : 2 ≤ 7    ∧ ∀ d, d ∣ 7    → d = 1 ∨ d = 7    := prime_of_isPrimeBound (bound := 3)  (by decide)
theorem p11   : 2 ≤ 11   ∧ ∀ d, d ∣ 11   → d = 1 ∨ d = 11   := prime_of_isPrimeBound (bound := 4)  (by decide)
theorem p29   : 2 ≤ 29   ∧ ∀ d, d ∣ 29   → d = 1 ∨ d = 29   := prime_of_isPrimeBound (bound := 6)  (by decide)
theorem p37   : 2 ≤ 37   ∧ ∀ d, d ∣ 37   → d = 1 ∨ d = 37   := prime_of_isPrimeBound (bound := 7)  (by decide)
theorem p101  : 2 ≤ 101  ∧ ∀ d, d ∣ 101  → d = 1 ∨ d = 101  := prime_of_isPrimeBound (bound := 11) (by decide)
theorem p6521 : 2 ≤ 6521 ∧ ∀ d, d ∣ 6521 → d = 1 ∨ d = 6521 := prime_of_isPrimeBound (bound := 81) (by decide)

def N3 : Nat := 278129550930
def HS3 : Nat := 128799341

def allDivsN3 : List Nat :=
  mulDivs 2 (mulDivs 3 (mulDivs 5 (mulDivs 7 (mulDivs 29 (mulDivs 37
    (mulSqDivs 11 (mulSqDivs 101 [1])))))))

theorem dvd_N3_mem_allDivsN3 {d : Nat} (hd : d ∣ N3) : d ∈ allDivsN3 := by
  have hN : N3 = 2 * (3 * (5 * (7 * (29 * (37 * (11 * (11 * (101 * (101 * 1))))))))) := by decide
  rw [hN] at hd
  apply mem_mulDivs_of_dvd p2 _ hd
  intro x hx; apply mem_mulDivs_of_dvd p3 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p5 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p7 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p29 _ hx
  intro x hx; apply mem_mulDivs_of_dvd p37 _ hx
  intro x hx; apply mem_mulSqDivs_of_dvd p11 _ hx
  intro x hx; apply mem_mulSqDivs_of_dvd p101 _ hx
  intro x hx; have h1 := Nat.dvd_one.mp hx; subst h1; decide

/-! ## Section 4: Dimension k = 3 Record Disproof (N3 = 278,129,550,930) -/

def smallDivs3X : List Nat := allDivsN3.filter (fun x => x * x * x ≤ N3)
def smallDivs3Y : List Nat := allDivsN3.filter (fun y => y * y ≤ N3)

def checkAllBoxes3 : Bool :=
  smallDivs3X.all fun x =>
    smallDivs3Y.all fun y =>
      if x ≤ y && N3 % (x * y) == 0 then
        let z := N3 / (x * y)
        if y ≤ z then HS3 ≤ halfSurface3 x y z else true
      else true

theorem checkAllBoxes3_true : checkAllBoxes3 = true := by decide

theorem lower_bound_all_boxes3 {x y z : Nat} (hadm : IsAdmissible3 N3 x y z) :
    HS3 ≤ halfSurface3 x y z := by
  obtain ⟨hx0, hxy, hyz, hprod⟩ := hadm
  have hx_dvd : x ∣ N3 := ⟨y * z, by rw [← hprod, Nat.mul_assoc]⟩
  have hy_dvd : y ∣ N3 := ⟨x * z, by rw [← hprod, Nat.mul_comm x y, Nat.mul_assoc]⟩
  have hx3 : x * x * x ≤ N3 := by
    have h1 : x * x ≤ x * y := Nat.mul_le_mul_left x hxy
    have h2 : x * x * x ≤ x * y * z := Nat.mul_le_mul h1 (Nat.le_trans hxy hyz)
    omega
  have hy2 : y * y ≤ N3 := by
    have h1 : 1 * (y * y) ≤ x * (y * z) := Nat.mul_le_mul hx0 (Nat.mul_le_mul_left y hyz)
    rw [Nat.one_mul, ← Nat.mul_assoc, hprod] at h1
    exact h1
  have hx_mem : x ∈ smallDivs3X := by
    simp only [smallDivs3X, List.mem_filter, decide_eq_true_eq]
    exact ⟨dvd_N3_mem_allDivsN3 hx_dvd, hx3⟩
  have hy_mem : y ∈ smallDivs3Y := by
    simp only [smallDivs3Y, List.mem_filter, decide_eq_true_eq]
    exact ⟨dvd_N3_mem_allDivsN3 hy_dvd, hy2⟩
  have hall := List.all_eq_true.mp checkAllBoxes3_true x hx_mem
  have hall2 := List.all_eq_true.mp hall y hy_mem
  have hxy_pos : 0 < x * y := Nat.mul_pos hx0 (Nat.lt_of_lt_of_le hx0 hxy)
  have hmod : N3 % (x * y) = 0 := by rw [← hprod]; exact Nat.mul_mod_right (x * y) z
  have hdiv : N3 / (x * y) = z := by rw [← hprod]; exact Nat.mul_div_cancel_left z hxy_pos
  simp only [hxy, hmod, hdiv, hyz, decide_true, Bool.and_self, ite_true, beq_self_eq_true] at hall2
  exact of_decide_eq_true hall2

theorem box3_1_is_minimizer : IsMinimizer3 N3 5555 6699 7474 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun x y z hadm => ?_⟩
  have hhs : halfSurface3 5555 6699 7474 = HS3 := by decide
  rw [hhs]; exact lower_bound_all_boxes3 hadm

theorem box3_2_is_minimizer : IsMinimizer3 N3 5858 6105 7777 := by
  refine ⟨⟨by decide, by decide, by decide, by decide⟩, fun x y z hadm => ?_⟩
  have hhs : halfSurface3 5858 6105 7777 = HS3 := by decide
  rw [hhs]; exact lower_bound_all_boxes3 hadm

theorem disproof_rotge_tenenbaum_k3_record : ¬ UniqueMinBox3 := by
  intro huniq
  have heq := huniq N3 (by decide) 5555 6699 7474 5858 6105 7777 box3_1_is_minimizer box3_2_is_minimizer
  exact (by decide : (5555 : Nat) ≠ 5858) heq.1

/-! ## Section 5: Dimension k = 4 Record Disproof (N4 = 1,813,682,801,614,530) -/

def N4 : Nat := 1813682801614530
def HS4 : Nat := 1118030053591

/-- Helper algebraic expansion for `am_gm3_sorted` with opaque `t`. -/
theorem am_gm3_poly (x a b t : Nat) (ht_def : t = 2 * a + b) :
    27 * x * (x + a) * (x + a + b) ≤ (3 * x + t) * (3 * x + t) * (3 * x + t) := by
  have hkey : 27 * (a * (a + b)) ≤ 9 * (t * t) := by
    have ht : t * t = 4 * (a * a) + 4 * (a * b) + b * b := by
      rw [ht_def]
      calc (2 * a + b) * (2 * a + b)
          = 2 * a * (2 * a + b) + b * (2 * a + b) := Nat.add_mul ..
        _ = 2 * a * (2 * a) + 2 * a * b + (b * (2 * a) + b * b) := by rw [Nat.mul_add, Nat.mul_add]
        _ = 4 * (a * a) + 4 * (a * b) + b * b := by
            have h1 : 2 * a * (2 * a) = 4 * (a * a) := by
              calc 2 * a * (2 * a) = (2 * 2) * (a * a) := by ac_rfl
              _ = 4 * (a * a) := rfl
            have h2 : 2 * a * b + b * (2 * a) = 4 * (a * b) := by
              have hc : b * (2 * a) = 2 * (a * b) := by ac_rfl
              have hd : 2 * a * b = 2 * (a * b) := by ac_rfl
              rw [hc, hd]; omega
            omega
    have hprod : a * (a + b) = a * a + a * b := Nat.mul_add a a b
    omega
  have hlhs : 27 * x * (x + a) * (x + a + b) =
      27 * (x * x * x) + 27 * (x * x * t) + 27 * (x * (a * (a + b))) := by
    have h1 : (x + a) * (x + a + b) = x * x + x * t + a * (a + b) := by
      have hsub : x + a + b = x + (a + b) := by omega
      rw [hsub, Nat.add_mul, Nat.mul_add x x (a + b), Nat.mul_add a x (a + b)]
      have h2 : x * (a + b) + a * x = x * t := by
        rw [ht_def, Nat.mul_add, Nat.mul_add, Nat.mul_comm a x]
        have : x * (2 * a) = x * a + x * a := by
          have : 2 * a = a + a := by omega
          rw [this, Nat.mul_add]
        omega
      omega
    calc 27 * x * (x + a) * (x + a + b)
        = 27 * (x * ((x + a) * (x + a + b))) := by ac_rfl
      _ = 27 * (x * (x * x + x * t + a * (a + b))) := by rw [h1]
      _ = 27 * (x * (x * x + x * t) + x * (a * (a + b))) := by rw [Nat.mul_add]
      _ = 27 * (x * (x * x) + x * (x * t) + x * (a * (a + b))) := by rw [Nat.mul_add x (x * x) (x * t)]
      _ = 27 * (x * x * x) + 27 * (x * x * t) + 27 * (x * (a * (a + b))) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_assoc x x x, Nat.mul_assoc x x t]
  have hrhs : (3 * x + t) * (3 * x + t) * (3 * x + t) =
      27 * (x * x * x) + 27 * (x * x * t) + 9 * (x * (t * t)) + t * t * t := by
    have hsq : (3 * x + t) * (3 * x + t) = 9 * (x * x) + 6 * (x * t) + t * t := by
      calc (3 * x + t) * (3 * x + t)
          = 3 * x * (3 * x + t) + t * (3 * x + t) := Nat.add_mul ..
        _ = 3 * x * (3 * x) + 3 * x * t + (t * (3 * x) + t * t) := by rw [Nat.mul_add, Nat.mul_add]
        _ = 9 * (x * x) + 6 * (x * t) + t * t := by
            have h1 : 3 * x * (3 * x) = 9 * (x * x) := by
              calc 3 * x * (3 * x) = (3 * 3) * (x * x) := by ac_rfl
              _ = 9 * (x * x) := rfl
            have h2 : 3 * x * t + t * (3 * x) = 6 * (x * t) := by
              have ha : 3 * x * t = 3 * (x * t) := by ac_rfl
              have hb : t * (3 * x) = 3 * (x * t) := by ac_rfl
              rw [ha, hb]; omega
            omega
    rw [hsq, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    have c1 : 9 * (x * x) * (3 * x) = 27 * (x * x * x) := by
      calc 9 * (x * x) * (3 * x) = (9 * 3) * (x * x * x) := by ac_rfl
      _ = 27 * (x * x * x) := rfl
    have c2 : 6 * (x * t) * (3 * x) = 18 * (x * x * t) := by
      calc 6 * (x * t) * (3 * x) = (6 * 3) * (x * x * t) := by ac_rfl
      _ = 18 * (x * x * t) := rfl
    have c3 : t * t * (3 * x) = 3 * (x * (t * t)) := by ac_rfl
    have c4 : 9 * (x * x) * t = 9 * (x * x * t) := by ac_rfl
    have c5 : 6 * (x * t) * t = 6 * (x * (t * t)) := by ac_rfl
    rw [c1, c2, c3, c4, c5]
    omega
  rw [hlhs, hrhs]
  have hmul : x * (27 * (a * (a + b))) ≤ x * (9 * (t * t)) := Nat.mul_le_mul_left x hkey
  have hl : 27 * (x * (a * (a + b))) = x * (27 * (a * (a + b))) := by ac_rfl
  have hr : 9 * (x * (t * t)) = x * (9 * (t * t)) := by ac_rfl
  omega

/-- Pure-Nat 3-variable AM-GM: `27 * x * y * z ≤ (x + y + z)^3` for `x ≤ y ≤ z`. -/
theorem am_gm3_sorted {x y z : Nat} (hxy : x ≤ y) (hyz : y ≤ z) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hxy
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hyz
  have hS : x + (x + a) + (x + a + b) = 3 * x + (2 * a + b) := by omega
  rw [hS]
  exact am_gm3_poly x a b (2 * a + b) rfl

theorem am_gm3 (x y z : Nat) :
    27 * x * y * z ≤ (x + y + z) * (x + y + z) * (x + y + z) := by
  by_cases hxy : x ≤ y
  · by_cases hyz : y ≤ z
    · exact am_gm3_sorted hxy hyz
    · by_cases hxz : x ≤ z
      · have h := am_gm3_sorted hxz (by omega : z ≤ y)
        have hm : 27 * x * y * z = 27 * x * z * y := by ac_rfl
        have hs : x + y + z = x + z + y := by omega
        rw [hm, hs]; exact h
      · have h := am_gm3_sorted (by omega : z ≤ x) hxy
        have hm : 27 * x * y * z = 27 * z * x * y := by ac_rfl
        have hs : x + y + z = z + x + y := by omega
        rw [hm, hs]; exact h
  · by_cases hxz : x ≤ z
    · have h := am_gm3_sorted (by omega : y ≤ x) hxz
      have hm : 27 * x * y * z = 27 * y * x * z := by ac_rfl
      have hs : x + y + z = y + x + z := by omega
      rw [hm, hs]; exact h
    · by_cases hyz : y ≤ z
      · have h := am_gm3_sorted hyz (by omega : z ≤ x)
        have hm : 27 * x * y * z = 27 * y * z * x := by ac_rfl
        have hs : x + y + z = y + z + x := by omega
        rw [hm, hs]; exact h
      · have h := am_gm3_sorted (by omega : z ≤ y) (by omega : y ≤ x)
        have hm : 27 * x * y * z = 27 * z * y * x := by ac_rfl
        have hs : x + y + z = z + y + x := by omega
        rw [hm, hs]; exact h

/-- Unsorted 3-box lower bound on `N3`. -/
theorem lower_bound_unsorted3 {x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxyz : x * y * z = N3) : HS3 ≤ x * y + y * z + z * x := by
  by_cases h1 : x ≤ y
  · by_cases h2 : y ≤ z
    · exact lower_bound_all_boxes3 ⟨hx, h1, h2, hxyz⟩
    · by_cases h3 : x ≤ z
      · have h := lower_bound_all_boxes3 (x := x) (y := z) (z := y)
          ⟨hx, h3, by omega, by rw [← hxyz]; ac_rfl⟩
        unfold halfSurface3 at h
        have e1 : z * y = y * z := Nat.mul_comm z y
        have e2 : y * x = x * y := Nat.mul_comm y x
        have e3 : x * z = z * x := Nat.mul_comm x z
        omega
      · have h := lower_bound_all_boxes3 (x := z) (y := x) (z := y)
          ⟨hz, by omega, h1, by rw [← hxyz]; ac_rfl⟩
        unfold halfSurface3 at h
        have e1 : y * z = z * y := Nat.mul_comm y z
        omega
  · by_cases h2 : x ≤ z
    · have h := lower_bound_all_boxes3 (x := y) (y := x) (z := z)
        ⟨hy, by omega, h2, by rw [← hxyz]; ac_rfl⟩
      unfold halfSurface3 at h
      have e1 : y * x = x * y := Nat.mul_comm y x
      have e2 : x * z = z * x := Nat.mul_comm x z
      have e3 : z * y = y * z := Nat.mul_comm z y
      omega
    · by_cases h3 : y ≤ z
      · have h := lower_bound_all_boxes3 (x := y) (y := z) (z := x)
          ⟨hy, h3, by omega, by rw [← hxyz]; ac_rfl⟩
        unfold halfSurface3 at h
        omega
      · have h := lower_bound_all_boxes3 (x := z) (y := y) (z := x)
          ⟨hz, by omega, by omega, by rw [← hxyz]; ac_rfl⟩
        unfold halfSurface3 at h
        have e1 : z * y = y * z := Nat.mul_comm z y
        have e2 : y * x = x * y := Nat.mul_comm y x
        have e3 : x * z = z * x := Nat.mul_comm x z
        omega

/-- Lower bound for any 3 positive edges `(a, b, c)` and distinguished edge `u = 6521 * m`
    with `a * b * c * m = N3`. -/
theorem lower_bound_4_with_prime_factor {a b c m : Nat}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (hprod : a * b * c * m = N3) :
    HS4 ≤ a * b * c + (6521 * m) * (a * b + b * c + c * a) := by
  by_cases hm1 : m = 1
  · subst hm1
    simp only [Nat.mul_one] at hprod ⊢
    have hhs3 : HS3 ≤ a * b + b * c + c * a := lower_bound_unsorted3 ha hb hc hprod
    have hN3_eq : HS4 = N3 + 6521 * HS3 := by decide
    have hmul : 6521 * HS3 ≤ 6521 * (a * b + b * c + c * a) := Nat.mul_le_mul_left 6521 hhs3
    omega
  · -- m ≥ 2
    let S := a * b + b * c + c * a
    change HS4 ≤ a * b * c + (6521 * m) * S
    have ham : 27 * (a * b) * (b * c) * (c * a) ≤ S * S * S := am_gm3 (a * b) (b * c) (c * a)
    have hcube : (a * b) * (b * c) * (c * a) = (a * b * c) * (a * b * c) := by ac_rfl
    have ham2 : 27 * ((a * b * c) * (a * b * c)) ≤ S * S * S := by
      have hre : 27 * ((a * b * c) * (a * b * c)) = 27 * (a * b) * (b * c) * (c * a) := by
        rw [← hcube]; ac_rfl
      rw [hre]; exact ham
    by_cases hm2 : m = 2
    · subst hm2
      have habc : a * b * c = 139064775465 := by
        have hN3 : N3 = 139064775465 * 2 := by decide
        omega
      rw [habc] at ham2 ⊢
      have hS_ge : 75062513 ≤ S := Nat.le_of_not_lt fun hlt => by
        have hle : S ≤ 75062512 := by omega
        have hS3 : S * S * S ≤ 75062512 * 75062512 * 75062512 :=
          Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
        have hnum : 75062512 * 75062512 * 75062512 < 27 * (139064775465 * 139064775465) := by decide
        omega
      have hnum2 : HS4 ≤ 139064775465 + 6521 * 2 * 75062513 := by decide
      have hmul : 6521 * 2 * 75062513 ≤ 6521 * 2 * S := Nat.mul_le_mul_left (6521 * 2) hS_ge
      omega
    · -- m ≥ 3
      have hm3 : 3 ≤ m := by omega
      have hmS3 : 27 * (m * (N3 * N3)) ≤ (m * S) * (m * S) * (m * S) := by
        have h1 : m * m * m * (27 * ((a * b * c) * (a * b * c))) ≤ m * m * m * (S * S * S) :=
          Nat.mul_le_mul_left (m * m * m) ham2
        have hl : m * m * m * (27 * ((a * b * c) * (a * b * c))) = 27 * (m * (N3 * N3)) := by
          rw [← hprod]; ac_rfl
        have hr : m * m * m * (S * S * S) = (m * S) * (m * S) * (m * S) := by ac_rfl
        rw [hl, hr] at h1
        exact h1
      have h3N3 : 27 * (3 * (N3 * N3)) ≤ 27 * (m * (N3 * N3)) :=
        Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right (N3 * N3) hm3)
      have hmS_ge : 171450706 ≤ m * S := Nat.le_of_not_lt fun hlt => by
        have hle : m * S ≤ 171450705 := by omega
        have hcub : (m * S) * (m * S) * (m * S) ≤ 171450705 * 171450705 * 171450705 :=
          Nat.mul_le_mul (Nat.mul_le_mul hle hle) hle
        have hnum : 171450705 * 171450705 * 171450705 < 27 * (3 * (N3 * N3)) := by decide
        omega
      have hnum2 : HS4 ≤ 6521 * 171450706 := by decide
      have hmul : 6521 * 171450706 ≤ 6521 * (m * S) := Nat.mul_le_mul_left 6521 hmS_ge
      have hassoc : (6521 * m) * S = 6521 * (m * S) := Nat.mul_assoc 6521 m S
      omega

theorem lower_bound_all_boxes4 {w x y z : Nat} (hadm : IsAdmissible4 N4 w x y z) :
    HS4 ≤ halfSurface4 w x y z := by
  obtain ⟨hw0, hwx, hxy, hyz, hprod⟩ := hadm
  have hx0 : 0 < x := Nat.lt_of_lt_of_le hw0 hwx
  have hy0 : 0 < y := Nat.lt_of_lt_of_le hx0 hxy
  have hz0 : 0 < z := Nat.lt_of_lt_of_le hy0 hyz
  have hN4 : N4 = 6521 * N3 := by decide
  have hp_dvd : 6521 ∣ w * x * y * z := ⟨N3, by rw [hprod, hN4]⟩
  have hsplit : 6521 ∣ w ∨ 6521 ∣ x ∨ 6521 ∣ y ∨ 6521 ∣ z := by
    rcases prime_dvd_mul p6521 hp_dvd with h1 | hz_dvd
    · rcases prime_dvd_mul p6521 h1 with h2 | hy_dvd
      · rcases prime_dvd_mul p6521 h2 with hw_dvd | hx_dvd
        · exact Or.inl hw_dvd
        · exact Or.inr (Or.inl hx_dvd)
      · exact Or.inr (Or.inr (Or.inl hy_dvd))
    · exact Or.inr (Or.inr (Or.inr hz_dvd))
  have hp_pos : 0 < 6521 := by decide
  rcases hsplit with ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm0 : 0 < m := by
      by_cases h : m = 0
      · subst h; simp at hw0
      · omega
    have hprod' : x * y * z * m = N3 := by
      have : 6521 * (x * y * z * m) = 6521 * N3 := by
        rw [← hN4, ← hprod]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have h := lower_bound_4_with_prime_factor hx0 hy0 hz0 hm0 hprod'
    unfold halfSurface4
    have heq : 6521 * m * x * y + 6521 * m * x * z + 6521 * m * y * z + x * y * z =
        x * y * z + (6521 * m) * (x * y + y * z + z * x) := by
      rw [Nat.mul_add, Nat.mul_add]
      have e1 : 6521 * m * x * y = 6521 * m * (x * y) := by ac_rfl
      have e2 : 6521 * m * x * z = 6521 * m * (z * x) := by ac_rfl
      have e3 : 6521 * m * y * z = 6521 * m * (y * z) := by ac_rfl
      omega
    omega
  · have hm0 : 0 < m := by
      by_cases h : m = 0
      · subst h; simp at hx0
      · omega
    have hprod' : w * y * z * m = N3 := by
      have : 6521 * (w * y * z * m) = 6521 * N3 := by
        rw [← hN4, ← hprod]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have h := lower_bound_4_with_prime_factor hw0 hy0 hz0 hm0 hprod'
    unfold halfSurface4
    have heq : w * (6521 * m) * y + w * (6521 * m) * z + w * y * z + 6521 * m * y * z =
        w * y * z + (6521 * m) * (w * y + y * z + z * w) := by
      rw [Nat.mul_add, Nat.mul_add]
      have e1 : w * (6521 * m) * y = 6521 * m * (w * y) := by ac_rfl
      have e2 : w * (6521 * m) * z = 6521 * m * (z * w) := by ac_rfl
      have e3 : 6521 * m * y * z = 6521 * m * (y * z) := by ac_rfl
      omega
    omega
  · have hm0 : 0 < m := by
      by_cases h : m = 0
      · subst h; simp at hy0
      · omega
    have hprod' : w * x * z * m = N3 := by
      have : 6521 * (w * x * z * m) = 6521 * N3 := by
        rw [← hN4, ← hprod]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have h := lower_bound_4_with_prime_factor hw0 hx0 hz0 hm0 hprod'
    unfold halfSurface4
    have heq : w * x * (6521 * m) + w * x * z + w * (6521 * m) * z + x * (6521 * m) * z =
        w * x * z + (6521 * m) * (w * x + x * z + z * w) := by
      rw [Nat.mul_add, Nat.mul_add]
      have e1 : w * x * (6521 * m) = 6521 * m * (w * x) := by ac_rfl
      have e2 : w * (6521 * m) * z = 6521 * m * (z * w) := by ac_rfl
      have e3 : x * (6521 * m) * z = 6521 * m * (x * z) := by ac_rfl
      omega
    omega
  · have hm0 : 0 < m := by
      by_cases h : m = 0
      · subst h; simp at hz0
      · omega
    have hprod' : w * x * y * m = N3 := by
      have : 6521 * (w * x * y * m) = 6521 * N3 := by
        rw [← hN4, ← hprod]; ac_rfl
      exact Nat.eq_of_mul_eq_mul_left hp_pos this
    have h := lower_bound_4_with_prime_factor hw0 hx0 hy0 hm0 hprod'
    unfold halfSurface4
    have heq : w * x * y + w * x * (6521 * m) + w * y * (6521 * m) + x * y * (6521 * m) =
        w * x * y + (6521 * m) * (w * x + x * y + y * w) := by
      rw [Nat.mul_add, Nat.mul_add]
      have e1 : w * x * (6521 * m) = 6521 * m * (w * x) := by ac_rfl
      have e2 : w * y * (6521 * m) = 6521 * m * (y * w) := by ac_rfl
      have e3 : x * y * (6521 * m) = 6521 * m * (x * y) := by ac_rfl
      omega
    omega

theorem box4_1_is_minimizer : IsMinimizer4 N4 5555 6521 6699 7474 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, fun w x y z hadm => ?_⟩
  have hhs : halfSurface4 5555 6521 6699 7474 = HS4 := by decide
  rw [hhs]; exact lower_bound_all_boxes4 hadm

theorem box4_2_is_minimizer : IsMinimizer4 N4 5858 6105 6521 7777 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, fun w x y z hadm => ?_⟩
  have hhs : halfSurface4 5858 6105 6521 7777 = HS4 := by decide
  rw [hhs]; exact lower_bound_all_boxes4 hadm

theorem disproof_rotge_tenenbaum_k4_record : ¬ UniqueMinBox4 := by
  intro huniq
  have heq := huniq N4 (by decide) 5555 6521 6699 7474 5858 6105 6521 7777 box4_1_is_minimizer box4_2_is_minimizer
  exact (by decide : (5555 : Nat) ≠ 5858) heq.1

#print axioms disproof_rotge_tenenbaum_k3_record
#print axioms disproof_rotge_tenenbaum_k4_record

end RotgeTenenbaumRecord278B
