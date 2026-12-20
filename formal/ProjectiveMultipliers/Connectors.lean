import ProjectiveMultipliers.WordWitness

/-! A single finite table of positive connectors valid for all
projectively distinct pairs of determinant-one complex matrices. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

variable {H : Subgroup Lift} (D : Data H)

private theorem trace_formula (X : Lift) (j : ℕ) :
    traceSq (X * D.Z^j) = (mat X 0 0 * D.z^j + mat X 1 1 * D.z⁻¹^j)^2 := by
  have hm : mat (X * D.Z^j) = mat X * (mat D.Z)^j := by
    simp only [mat, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow]
  rw [traceSq, hm, D.diag, diagonal_pow, Matrix.trace_fin_two]
  simp only [Matrix.mul_diagonal, Pi.pow_apply, cons_val_zero, cons_val_one]

include D in
/-- H supplies the initial nonzero evaluation. It suffices to avoid
eleven incidences before choosing a power from zero to four. -/
theorem group_probe (X : Lift) {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ g ∈ H, probe X v w g ≠ 0 := by
  let p : Bool → Vec := fun b => if b then v else w
  have hp (b : Bool) : p b ≠ 0 := by cases b <;> simp [p, hv, hw]
  let u : Option (Bool × Fin 5) → Vec
    | none => ![1,0]
    | some (b,j) => mat (D.Z^j.val) *ᵥ p b
  let t : Option (Bool × Fin 5) → Vec
    | none => ![0,1]
    | some (b,_) => p b
  have hu (i) : u i ≠ 0 := by
    match i with
    | none => exact fun h => one_ne_zero (congrFun h 0)
    | some (b,j) => exact image_ne _ (hp b)
  have ht (i) : t i ≠ 0 := by
    match i with
    | none => exact fun h => one_ne_zero (congrFun h 1)
    | some (b,_) => exact hp b
  obtain ⟨g,hg,h⟩ := avoid_finite D X u t hu ht
  have ha : mat (X*g) 0 0 ≠ 0 := by
    simpa only [u, t, wedge, mulVec, dotProduct, Fin.sum_univ_two, cons_val_one,
      cons_val_zero, mul_zero, mul_one, add_zero, sub_zero] using h none
  obtain ⟨j,hj,hj'⟩ := nonreal_five (mat (X*g) 1 1) ha D.large D.twist
  refine ⟨g*D.Z^j, H.mul_mem hg (H.pow_mem D.hZ _), ?_⟩
  have hm (b : Bool) : moves (X*g*D.Z^j) (p b) ≠ 0 := by
    have hi : wedge (mat (X*g) *ᵥ mat (D.Z^j) *ᵥ p b) (p b) ≠ 0 :=
      h (some (b, ⟨j,hj⟩))
    simpa only [moves, mat, mulVec_mulVec, SpecialLinearGroup.coe_mul] using hi
  rw [probe, ← mul_assoc X g, trace_formula D]
  exact mul_ne_zero (sub_ne_zero.mpr hj') (mul_ne_zero (hm true) (hm false))

/-- The 135-word lemma in the eigenbasis of the loxodromic witness.
The table and its cardinality are independent of X and Y. -/
theorem positive_connectors (S : Subsemigroup Lift) (hs : (S : Set Lift).Nonempty)
    (D : Data (Subgroup.closure (S : Set Lift))) :
    ∃ T : Set Lift, T ⊆ S ∧ T.Finite ∧ T.ncard ≤ 135 ∧
      ∀ X Y : Lift, distinct X Y → ∃ t ∈ T,
        traceSq (X*t) ≠ conj (traceSq (X*t)) ∧ noCommonLine (X*t) (Y*t) := by
  obtain ⟨T,hT,hfin,hsize,h⟩ := matrix_table S hs
  refine ⟨T,hT,hfin,hsize,?_⟩
  intro X Y hd
  obtain ⟨u,v,hu,hv,hsuff⟩ := test_suffices hd
  obtain ⟨t,ht,ht'⟩ := h X u v (group_probe D X hu hv)
  exact ⟨t,ht,hsuff t ht'⟩

end ProjectiveMultipliers
