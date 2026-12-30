module

public import PriceWitt.Theta
public import Mathlib.Data.Nat.Choose.Lucas

/-! Integral generation by Frobenius weights via residue-field moments. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

/-- Evaluate the table against a power function after taking constant coefficients. -/
def moment (d : ℕ) (z : Table O K) : K :=
  ∑ t : K, ρ (z.coeff t) * t ^ d

@[simp] theorem moment_pt (d : ℕ) (t : K) : moment d (pt O t) = t ^ d := by
  classical
  simp [moment, pt, Finsupp.single_apply]

theorem moment_add (d : ℕ) (x y : Table O K) :
    moment d (x + y) = moment d x + moment d y := by
  simp only [moment, coeff_add, _root_.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem moment_smul (d : ℕ) (c : O) (x : Table O K) :
    moment d (c • x) = ρ c * moment d x := by
  simp only [moment, coeff_smul, _root_.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

theorem moment_sum {ι : Type*} (d : ℕ) (s : Finset ι) (f : ι → Table O K) :
    moment d (∑ i ∈ s, f i) = ∑ i ∈ s, moment d (f i) := by
  simp only [moment, coeff_sum, _root_.sum_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem moment_step (d : ℕ) (t : K) :
    moment d (step O t) = t ^ d - 0 ^ d := by
  rw [step, ← pt_zero (G := K), sub_eq_add_neg, ← neg_one_smul O, moment_add,
    moment_smul, moment_pt, moment_pt, map_neg, map_one, neg_one_mul, sub_eq_add_neg]

/-- Moments turn convolution into binomial convolution in the residue field. -/
theorem moment_mul (d : ℕ) (x y : Table O K) :
    moment d (x * y) = ∑ m ∈ range (d+1),
      moment m x * moment (d-m) y * (d.choose m : K) := by
  induction x using table_ind with
  | point t =>
    induction y using table_ind with
    | point u => simp only [← pt_sum, moment_pt, add_pow]
    | add a b ha hb =>
      simp only [mul_add, moment_add, ha, hb, add_mul, Finset.sum_add_distrib]
    | smul c a ha =>
      simp only [mul_smul_comm, moment_smul, ha, Finset.mul_sum]
      apply sum_congr rfl
      intro i _
      ring
  | add a b ha hb => simp only [add_mul, moment_add, ha, hb, Finset.sum_add_distrib]
  | smul c a ha => simp only [smul_mul_assoc, moment_smul, ha, Finset.mul_sum, mul_assoc]

theorem theta_moment_le {k d : ℕ} (hk : 0 < k) (hq : k < Fintype.card K)
    (hd : d ≤ k) :
    moment d (theta p K k) = if d = k then -1 else 0 := by
  rw [theta, moment_sum]
  simp only [moment_smul, moment_step, map_pow, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero]
  by_cases hd0 : d = 0
  · simp [hd0, hk.ne]
  by_cases he : d = k
  · subst d
    classical
    have h (t : K) : t⁻¹ ^ k * (t ^ k - 0 ^ k) = 1 - if t = 0 then 1 else 0 := by
      by_cases ht : t = 0
      · simp [ht]
      rw [zero_pow hk.ne', sub_zero, ← mul_pow, inv_mul_cancel₀ ht]
      simp [ht]
    simp_rw [h]
    simp [Finset.sum_sub_distrib]
  rw [ite_eq_right he]
  have h (t : K) : t⁻¹ ^ k * (t ^ d - 0 ^ d) = t⁻¹ ^ (k-d) := by
    by_cases ht : t = 0
    · simp [ht, zero_pow (show k-d ≠ 0 by omega)]
    rw [zero_pow hd0, sub_zero, pow_sub₀ _ (inv_ne_zero ht) hd,
      ← inv_pow, inv_inv]
  simp_rw [h]
  refine (Equiv.sum_comp (Equiv.inv K) (fun t => t ^ (k-d))).trans ?_
  exact FiniteField.sum_pow_lt_card_sub_one K _ (by omega)

/-- The product scalar is fixed by its coefficient at one. No division in the
Witt ring, even by the order of the additive group, is used. -/
def jacobi (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] (i j : ℕ) :
    WittVector p K :=
  (theta p K i * theta p K j).coeff 1

theorem theta_mul (i j : ℕ) :
    theta p K i * theta p K j = jacobi p K i j • theta p K (i+j) := by
  refine eigen_eq ((aug O K).mul_mem_right _ (theta_mem p K i)) ?_
  intro a ha
  rw [map_mul, eigen_unit i ha, eigen_unit j ha, smul_mul_assoc, mul_smul_comm,
    smul_smul, pow_add]

theorem jacobi_residue {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hq : i+j < Fintype.card K) :
    ρ (jacobi p K i j) = -((i+j).choose i : K) := by
  have h := moment_mul (i+j) (theta p K i) (theta p K j)
  rw [theta_mul, moment_smul, theta_moment_le (by omega) hq le_rfl,
    ite_eq_left rfl, mul_neg_one, Finset.sum_eq_single i] at h
  · rw [theta_moment_le hi (by omega) le_rfl, Nat.add_sub_cancel_left,
      theta_moment_le hj (by omega) le_rfl] at h
    simpa using congrArg Neg.neg h
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hm | hm
    · rw [theta_moment_le hi (by omega) hm.le, ite_eq_right hm.ne, zero_mul, zero_mul]
    have hl : i+j-m < j := by omega
    rw [theta_moment_le hj (by omega) hl.le, ite_eq_right hl.ne, mul_zero, zero_mul]
  · simp

variable [CharP K p]

theorem jacobi_unit {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hq : i+j < Fintype.card K) (hc : ¬ p ∣ (i+j).choose i) :
    IsUnit (jacobi p K i j) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, jacobi_residue hi hj hq,
    neg_ne_zero, ne_eq, CharP.cast_eq_zero_iff K p]
  exact hc

/-- If the residue characteristic does not divide the binomial coefficient,
the lower weights multiply to a unit times the desired weight. -/
theorem theta_from_product {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hq : i+j < Fintype.card K) (hc : ¬ p ∣ (i+j).choose i) :
    ∃ c : O, theta p K (i+j) = c • (theta p K i * theta p K j) := by
  obtain ⟨c, hc'⟩ := (jacobi_unit hi hj hq hc).exists_left_inv
  exact ⟨c, by rw [theta_mul, smul_smul, hc', one_smul]⟩

/-- Ordinary positive weights cover the character group exactly once. -/
theorem char_orthogonality (t : K) (ht : t ≠ 0) (hne : t ≠ 1) :
    ∑ i ∈ range (Fintype.card K - 1), (χ t) ^ (i+1) = 0 := by
  have h1 : χ t ≠ 1 := by
    intro h
    have h' := congrArg ρ h
    rw [map_one, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero] at h'
    exact hne h'
  have h := geom_sum_mul (χ t) (Fintype.card K - 1)
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one t ht, map_one, sub_self] at h
  have hs := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h1)
  simp only [pow_succ, ← Finset.sum_mul, hs, zero_mul]

/-- Fourier inversion over the units. Only the order of the multiplicative group
must be inverted, regardless of the ramification in the additive group ring. -/
theorem step_fourier (t : K) :
    ∑ i ∈ range (Fintype.card K - 1), (χ t) ^ (i+1) • theta p K (i+1) =
      ((Fintype.card K - 1 : ℕ) : O) • step O t := by
  by_cases ht : t = 0
  · simp [ht, WittVector.teichmuller_zero, step]
  simp only [theta, Finset.smul_sum, smul_smul, ← mul_pow, ← map_mul]
  rw [Finset.sum_comm, Fintype.sum_eq_single t]
  · rw [mul_inv_cancel₀ ht, map_one]
    simp [Nat.cast_smul_eq_nsmul]
  · intro u hu
    by_cases hu0 : u = 0
    · simp [hu0, step]
    have hne := mt (mul_inv_eq_one₀ hu0).mp (Ne.symm hu)
    rw [← Finset.sum_smul, char_orthogonality _ (mul_ne_zero ht (inv_ne_zero hu0)) hne,
      zero_smul]

theorem card_sub_one_unit : IsUnit (((Fintype.card K - 1 : ℕ)) : O) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [← WittVector.constantCoeff_apply, map_natCast, Nat.cast_sub hc,
    Nat.cast_card_eq_zero, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- The only weights that cannot be split into two strictly smaller positive
weights with a unit product constant are powers of the characteristic. -/
theorem theta_induction {a : ℕ} (ha : Fintype.card K = p ^ a)
    {P : Table O K → Prop}
    (gen : ∀ j < a, P (theta p K (p^j)))
    (smul : ∀ (c : O) x, P x → P (c • x))
    (mul : ∀ x y, P x → P y → P (x*y))
    {k : ℕ} (hk : 0 < k) (hq : k < Fintype.card K) :
    P (theta p K k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : ∀ i ∈ Icc 1 (k-1), p ∣ k.choose i
    · have hpow := Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (p := p) hk
        fun i hi => Nat.modEq_zero_iff_dvd.mpr (h i hi)
      have hlt : multiplicity p k < a := by
        apply (pow_lt_pow_iff_right₀ hp.out.one_lt).mp
        rw [← hpow, ← ha]
        exact hq
      exact hpow.symm ▸ gen _ hlt
    push Not at h
    obtain ⟨i, hi, hn⟩ := h
    rw [Finset.mem_Icc] at hi
    have hsum : i + (k-i) = k := by omega
    obtain ⟨c, hc⟩ := theta_from_product (p := p) (K := K)
      (i := i) (j := k-i) (by omega) (by omega) (by omega) (by rwa [hsum])
    rw [hsum] at hc
    rw [hc]
    exact smul _ _ (mul _ _ (ih i (by omega) (by omega) (by omega))
      (ih (k-i) (by omega) (by omega) (by omega)))

/-- The augmentation ideal is generated as a nonunital Witt algebra by
the Frobenius orbit of the first weight. -/
@[elab_as_elim]
theorem aug_induction {a : ℕ} (ha : Fintype.card K = p ^ a)
    {P : Table O K → Prop}
    (gen : ∀ j < a, P (theta p K (p^j)))
    (add : ∀ x y, P x → P y → P (x+y))
    (smul : ∀ (c : O) x, P x → P (c • x))
    (mul : ∀ x y, P x → P y → P (x*y))
    (x : Table O K) (hx : x ∈ aug O K) : P x := by
  have hall {k : ℕ} (hk : 0 < k) (hq : k < Fintype.card K) :=
    theta_induction ha gen smul mul hk hq
  have hz : P 0 := by
    simpa using smul 0 _ (hall Nat.one_pos Fintype.one_lt_card)
  refine aug_ind add smul ?_ hx
  intro t
  have hsum : P (∑ i ∈ range (Fintype.card K - 1), (χ t) ^ (i+1) • theta p K (i+1)) := by
    refine Finset.sum_induction _ P add hz ?_
    intro i hi
    rw [Finset.mem_range] at hi
    exact smul _ _ (hall (by omega) (by omega))
  obtain ⟨c, hc⟩ := (card_sub_one_unit (p := p) (K := K)).exists_left_inv
  have h := smul c _ hsum
  rw [step_fourier, smul_smul, hc, one_smul] at h
  exact h

end PhasePrices.Witt
