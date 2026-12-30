module

public import PricePolar.Mass
public import Mathlib.Algebra.GroupWithZero.Units.Equiv
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing
public import Mathlib.RingTheory.WittVector.Teichmuller
public import Mathlib.FieldTheory.Finite.Basic

/-! Scalar eigentables in the integral group ring of a finite field. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p

/-- Scalar substitution on the additive group of the field. -/
def scale (a : K) : K →+ K := AddMonoidHom.mulLeft a

omit [Fintype K] in
@[simp] theorem scale_apply (a b : K) : scale a b = a * b := rfl

/-- The unnormalized eigenvector. The term at zero always vanishes,
including at weight zero. -/
def theta (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    Table (WittVector p K) K :=
  ∑ t : K, (WittVector.teichmuller p t⁻¹) ^ k • step (WittVector p K) t

theorem theta_mem (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (k : ℕ) : theta p K k ∈ aug (WittVector p K) K := by
  rw [mem_aug, theta, map_sum]
  exact sum_eq_zero fun t _ => by rw [push_scale, mem_aug.mp (step_mem t), smul_zero]

theorem eigen_unit (k : ℕ) {a : K} (ha : a ≠ 0) :
    push O (scale a) (theta p K k) = (χ a) ^ k • theta p K k := by
  rw [theta, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_
  intro x
  simp only [push_scale, push_step, scale_apply, Equiv.mulLeft₀_apply,
    smul_smul, ← mul_pow, ← map_mul]
  rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

theorem eigen {k : ℕ} (hk : 0 < k) (a : K) :
    push O (scale a) (theta p K k) = (χ a) ^ k • theta p K k := by
  by_cases ha : a = 0
  · have h0 : scale (0 : K) = 0 := by ext; simp
    rw [ha, h0, mem_aug.mp (theta_mem p K k), WittVector.teichmuller_zero,
      zero_pow hk.ne', zero_smul]
  exact eigen_unit _ ha

theorem theta_coeff (k : ℕ) {t : K} (ht : t ≠ 0) :
    (theta p K k).coeff t = (χ t⁻¹) ^ k := by
  classical
  simp [theta, step, pt, one_def, Finsupp.single_apply, ht]

@[simp] theorem theta_coeff_one (k : ℕ) : (theta p K k).coeff 1 = 1 := by
  rw [theta_coeff _ one_ne_zero, inv_one, map_one, one_pow]

theorem theta_ne_zero (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (k : ℕ) : theta p K k ≠ 0 := by
  intro h
  have h1 := theta_coeff_one (p := p) (K := K) k
  rw [h, coeff_zero] at h1
  exact zero_ne_one h1

/-- Recover an augmentation table from its coefficients away from zero. -/
theorem aug_expansion {R : Type*} [CommRing R] {x : Table R K} (hx : x ∈ aug R K) :
    x = ∑ t : K, x.coeff t • step R t := by
  classical
  refine aug_ind (P := fun y => y = ∑ t : K, y.coeff t • step R t) ?_ ?_ ?_ hx
  · intro a b ha hb
    simp only [coeff_add, _root_.add_apply, add_smul, sum_add_distrib]
    exact congrArg₂ (· + ·) ha hb
  · intro c a ha
    simp only [coeff_smul, _root_.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    exact congrArg (c • ·) ha
  · intro v
    simp only [step, pt, one_def, coeff_sub, _root_.sub_apply,
      coeff_single, Finsupp.single_apply, sub_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_sub_distrib, Fintype.sum_ite_eq']
    simp

omit [Fintype K] in
theorem eigen_coeff {k : ℕ} {x : Table O K}
    (he : ∀ a : K, a ≠ 0 → push O (scale a) x = (χ a) ^ k • x)
    {t : K} (ht : t ≠ 0) : x.coeff t = x.coeff 1 * (χ t⁻¹) ^ k := by
  have h : (push O (scale t⁻¹) x).coeff (t⁻¹ * t) = x.coeff t := by
    simp only [push, mapDomainRingHom_apply, coeff_mapDomain]
    exact Finsupp.mapDomain_apply_of_injective
      (show Function.Injective (scale t⁻¹) from mul_right_injective₀ (inv_ne_zero ht)) x.coeff t
  rw [he _ (inv_ne_zero ht), inv_mul_cancel₀ ht, coeff_smul, _root_.smul_apply,
    smul_eq_mul, mul_comm] at h
  exact h.symm

/-- Only the nonzero substitutions are needed to determine the eigenline.
The value at zero is then fixed by augmentation. -/
theorem eigen_eq {k : ℕ} {x : Table O K} (hx : x ∈ aug O K)
    (he : ∀ a : K, a ≠ 0 → push O (scale a) x = (χ a) ^ k • x) :
    x = x.coeff 1 • theta p K k := by
  nth_rw 1 [aug_expansion hx]
  rw [theta, Finset.smul_sum]
  apply Fintype.sum_congr
  intro t
  by_cases ht : t = 0
  · simp [ht, step]
  rw [eigen_coeff he ht, mul_smul]

theorem eigen_line {k : ℕ} (_hk : 0 < k) {x : Table O K}
    (hx : x ∈ aug O K) (he : ∀ a : K, push O (scale a) x = (χ a) ^ k • x) :
    ∃ c : O, x = c • theta p K k :=
  ⟨_, eigen_eq hx fun a _ => he a⟩

/-! ### Cancellation without inverting the field size -/

variable {R : Type*} [CommRing R]

theorem sum_step : ∑ x : K, step R x = -weight R K := by
  simp only [step, Finset.sum_sub_distrib, weight, mass, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, neg_sub]

private theorem scaled_sum_step {c : K} (hc : c ≠ 0) :
    ∑ x : K, step R (x * c) = -weight R K := by
  rw [← sum_step]
  exact Fintype.sum_equiv (Equiv.mulRight₀ c hc) _ _ fun _ => rfl

private theorem pair_steps [DecidableEq K] {t : K} (ht : t ≠ 0) :
    ∑ x : K, step R x * step R (x * t) =
      weight R K + if t = -1 then weight R K else 0 := by
  have diff (x : K) : step R x * step R (x * t) =
      step R (x * (1 + t)) - step R x - step R (x * t) := by
    rw [mul_add, mul_one]
    simp only [step, pt_sum]
    ring
  simp only [diff, Finset.sum_sub_distrib, scaled_sum_step ht, sum_step]
  by_cases h : t = -1
  · simp [h, step]
  · rw [ite_eq_right h, scaled_sum_step (show 1 + t ≠ 0 by
      rw [add_comm, ne_eq, add_eq_zero_iff_eq_neg]
      exact h)]
    ring

/-- The opposite character uses a positive power rather than an inverse. -/
def mate (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    Table (WittVector p K) K :=
  ∑ t : K, (WittVector.teichmuller p t) ^ k • step (WittVector p K) t

theorem theta_mul_mate {k : ℕ} (hk : 0 < k) :
    theta p K k * mate p K k =
      ((∑ t : K, (χ t) ^ k) + (χ (-1 : K)) ^ k) • weight O K := by
  classical
  have h (x : K) : ((χ x⁻¹) ^ k • step O x) * mate p K k =
      ∑ t : K, (χ t) ^ k • (step O x * step O (x * t)) := by
    by_cases hx : x = 0
    · simp [hx, step]
    rw [mate, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft₀ x hx) _ _ ?_
    intro t
    simp only [Equiv.mulLeft₀_apply, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← mul_pow, ← map_mul]
    rw [mul_comm x t, mul_assoc, mul_inv_cancel₀ hx, mul_one]
  rw [theta, Finset.sum_mul]
  simp_rw [h]
  rw [Finset.sum_comm]
  have hterm (t : K) :
      ∑ x : K, (χ t) ^ k • (step O x * step O (x * t)) =
        (χ t) ^ k • weight O K +
          if t = -1 then (χ t) ^ k • weight O K else 0 := by
    by_cases ht : t = 0
    · simp [ht, WittVector.teichmuller_zero, zero_pow hk.ne']
    rw [← Finset.smul_sum, pair_steps ht, smul_add]
    split <;> simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Fintype.sum_ite_eq', ← Finset.sum_smul, add_smul]

variable [CharP K p]

omit [Fintype K] in
theorem witt_natCast_ne_zero {n : ℕ} (hn : 0 < n) : (n : O) ≠ 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h
    have hc : (n : K) = 0 := by
      simpa only [map_natCast, map_zero] using congrArg WittVector.constantCoeff h
    have hd := (CharP.cast_eq_zero_iff K p n).mp hc
    have hm := ih _ (Nat.div_lt_self hn hp.out.one_lt)
      (Nat.div_pos (Nat.le_of_dvd hn hd) hp.out.pos)
    have hmul : (↑(n / p) : O) * p = 0 := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hd, h]
    exact (mul_ne_zero hm (WittVector.irreducible p).ne_zero) hmul

omit [Fintype K] [CharP K p] in
theorem lift_ne_zero {t : K} (ht : t ≠ 0) : χ t ≠ 0 := by
  intro h
  apply ht
  simpa only [WittVector.teichmuller_coeff_zero, WittVector.zero_coeff] using
    congrArg (fun a : O => a.coeff 0) h

theorem mate_factor_ne_zero {k : ℕ} (hk : 0 < k) :
    (∑ t : K, (χ t) ^ k) + (χ (-1 : K)) ^ k ≠ 0 := by
  classical
  by_cases h : ∀ t : K, t ≠ 0 → (χ t) ^ k = 1
  · have hs (t : K) : (χ t) ^ k = 1 - if t = 0 then 1 else 0 := by
      by_cases ht : t = 0
      · simp [ht, WittVector.teichmuller_zero, zero_pow hk.ne']
      simp [h t ht, ht]
    rw [h _ (neg_ne_zero.mpr one_ne_zero)]
    simp only [hs, Finset.sum_sub_distrib, Fintype.sum_ite_eq', Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, sub_add_cancel]
    exact witt_natCast_ne_zero Fintype.card_pos
  push Not at h
  obtain ⟨a, ha, hne⟩ := h
  have hsum : (∑ t : K, (χ t) ^ k) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ ?_
    intro t
    rw [Equiv.mulLeft₀_apply, map_mul, mul_pow]
  rw [hsum, zero_add]
  exact pow_ne_zero _ (lift_ne_zero (neg_ne_zero.mpr one_ne_zero))

theorem weight_cancel {x : Table O K} (hx : x ∈ aug O K)
    (h : weight O K * x = 0) : x = 0 := by
  have hs : (Fintype.card K : O) • x = 0 := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    rw [weight, sub_mul, mul_comm (mass O K), kill_mass hx, sub_zero] at h
    exact h
  exact (smul_eq_zero.mp hs).resolve_left (witt_natCast_ne_zero Fintype.card_pos)

/-- Multiplication by every scalar eigentable is injective on augmentation,
including the trivial character. -/
theorem theta_cancel (k : ℕ) {x : Table O K} (hx : x ∈ aug O K)
    (h : theta p K k * x = 0) : x = 0 := by
  apply weight_cancel hx
  by_cases hk : 0 < k
  · have ht : (theta p K k * mate p K k) * x = 0 := by
      rw [mul_comm (theta p K k), mul_assoc, h, mul_zero]
    rw [theta_mul_mate hk, smul_mul_assoc] at ht
    exact (smul_eq_zero.mp ht).resolve_left (mate_factor_ne_zero hk)
  obtain rfl := Nat.eq_zero_of_not_pos hk
  simpa only [theta, pow_zero, one_smul, sum_step, neg_mul, neg_eq_zero] using h

end PhasePrices.Witt
