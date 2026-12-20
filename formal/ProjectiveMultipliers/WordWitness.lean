import ProjectiveMultipliers.Eigenlines

/-! An elementary incidence-avoidance argument in the eigenbasis of a
loxodromic element. No algebraic-geometry black box is used here. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix Filter
open scoped ComplexConjugate

/-- These conditions are in a fixed eigenbasis. The matrix W moves
both eigenlines of Z off the pair. -/
structure Data (H : Subgroup Lift) where
  Z : Lift
  W : Lift
  z : ℂ
  hZ : Z ∈ H
  hW : W ∈ H
  diag : mat Z = diagonal ![z,z⁻¹]
  full : ∀ i j, mat W i j ≠ 0
  large : 1 < ‖z‖
  twist : z^2 ≠ conj (z^2)

theorem eventually_nonzero {a b z : ℂ} (hz : 1 < ‖z‖)
    (h : a ≠ 0 ∨ b ≠ 0) :
    ∀ᶠ j : ℕ in atTop, a*z^j + b*z⁻¹^j ≠ 0 := by
  have hz₀ : z ≠ 0 := by
    intro h₀
    rw [h₀, norm_zero] at hz
    exact (not_lt_of_ge zero_le_one) hz
  by_cases ha : a = 0
  · have hb := h.resolve_left (not_not.mpr ha)
    exact Eventually.of_forall fun j => by
      rw [ha, zero_mul, zero_add]
      exact mul_ne_zero hb (pow_ne_zero _ (inv_ne_zero hz₀))
  have factor (j : ℕ) :
      (a*z^j + b*z⁻¹^j)*z^j = a*(z^2)^j + b := by
    rw [add_mul, mul_assoc b, ← mul_pow z⁻¹, inv_mul_cancel₀ hz₀, one_pow,
      mul_one, mul_assoc, ← mul_pow, pow_two]
  by_cases he : ∃ n : ℕ, a*z^n + b*z⁻¹^n = 0
  · obtain ⟨n, hn⟩ := he
    filter_upwards [eventually_gt_atTop n] with m hm
    intro h₀
    have heq : (z^2)^n = (z^2)^m := by
      apply mul_left_cancel₀ ha
      apply add_right_cancel (b := b)
      rw [← factor n, ← factor m, hn, h₀, zero_mul, zero_mul]
    have heq' := congrArg (fun t : ℂ => ‖t‖) heq
    simp only [norm_pow] at heq'
    exact (pow_right_strictMono₀ (one_lt_pow₀ hz (n := 2) (by decide)) hm).ne heq'
  · exact Eventually.of_forall fun n hn => he ⟨n,hn⟩

variable {H : Subgroup Lift} (D : Data H)

private theorem scaled_entry (X : Lift) (u : Vec) (i : Fin 2) (j : ℕ) :
    (mat (X * D.Z^j) *ᵥ u) i =
      (mat X i 0 * u 0)*D.z^j + (mat X i 1 * u 1)*D.z⁻¹^j := by
  have hm : mat (X * D.Z^j) = mat X * (mat D.Z)^j := by
    simp only [mat, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow]
  rw [hm, D.diag, diagonal_pow]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_diagonal,
    Pi.pow_apply, cons_val_zero, cons_val_one]
  ring

private theorem eventually_full {u : Vec} (hu : u ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ∀ i, (mat (D.W * D.Z^j) *ᵥ u) i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  simp only [scaled_entry D]
  apply eventually_nonzero D.large
  exact (vec_ne hu).imp (mul_ne_zero (D.full i 0)) (mul_ne_zero (D.full i 1))

private theorem eventually_avoids (X : Lift) {u v : Vec} (hu : ∀ i, u i ≠ 0)
    (hv : v ≠ 0) :
    ∀ᶠ j : ℕ in atTop, wedge (mat (X * D.Z^j) *ᵥ u) v ≠ 0 := by
  let a := mat X 0 0 * v 1 - mat X 1 0 * v 0
  let b := mat X 0 1 * v 1 - mat X 1 1 * v 0
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hn
    have hdet : mat X 0 0 * mat X 1 1 - mat X 0 1 * mat X 1 0 = 1 :=
      (Matrix.det_fin_two (mat X)).symm.trans (SpecialLinearGroup.det_coe X)
    obtain ⟨ha,hb⟩ := hn
    unfold a at ha
    unfold b at hb
    apply hv
    refine funext (Fin.forall_fin_two.mpr ?_)
    change v 0 = 0 ∧ v 1 = 0
    constructor
    · linear_combination mat X 0 1 * ha - mat X 0 0 * hb - v 0 * hdet
    · linear_combination mat X 1 1 * ha - mat X 1 0 * hb - v 1 * hdet
  have he (j : ℕ) : wedge (mat (X * D.Z^j) *ᵥ u) v =
      (a*u 0)*D.z^j + (b*u 1)*D.z⁻¹^j := by
    simp only [wedge, scaled_entry D, a, b]
    ring
  simp only [he]
  apply eventually_nonzero D.large
  exact hab.imp (fun h => mul_ne_zero h (hu 0)) (fun h => mul_ne_zero h (hu 1))

include D

/-- A single group element avoids finitely many projective incidences. -/
theorem avoid_finite (X : Lift) {ι : Type*} [Finite ι] (u v : ι → Vec)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    ∃ g ∈ H, ∀ i, wedge (mat (X*g) *ᵥ u i) (v i) ≠ 0 := by
  obtain ⟨k,hk⟩ := (eventually_all.mpr fun i => eventually_full D (hu i)).exists
  obtain ⟨j,hj⟩ := (eventually_all.mpr fun i =>
    eventually_avoids D X (hk i) (hv i)).exists
  refine ⟨D.Z^j*(D.W*D.Z^k), H.mul_mem (H.pow_mem D.hZ _)
    (H.mul_mem D.hW (H.pow_mem D.hZ _)), ?_⟩
  intro i
  have hi := hj i
  simpa only [mat, mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_assoc] using hi

end ProjectiveMultipliers
