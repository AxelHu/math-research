import CutOverlaps.PlaceSelectCone

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect


variable {v : Place} {C : ℝ} {X Y R : Mat} {z w : Vec}

/-- A large entry in the first column controls the other column,
using the determinant only once. -/
theorem column (s : Controlled v C X) (t : Controlled v C Y)
    (u : Signed X) (g : Signed Y) (k : v (Y 0 0) ≤ 2*v (X 0 0)) (i : Fin 2) :
    v ((Y⁻¹*X) i 1) ≤ C * v ((Y⁻¹*X) i 0) + 2*C := by
  have eq : (Y⁻¹*X) i 1 * X 0 0 =
      (Y⁻¹*X) i 0 * X 0 1 + Y⁻¹ i 1 * X.det := by
    rw [mul_entry,mul_entry,det_fin_two]
    ring
  have f := congrArg v eq
  rw [map_mul] at f
  apply le_of_mul_le_mul_right _ s.top
  rw [f]
  apply (v.add_le _ _).trans
  rw [map_mul,map_mul,u.abs v,mul_one]
  have hy := val_le v Y⁻¹ i 1
  rw [g.inverse_size] at hy
  have hy' := (hy.trans t.bound).trans
    (mul_le_mul_of_nonneg_left k (zero_le_one.trans t.big))
  linarith [mul_le_mul_of_nonneg_left (s.entry 0 1) (v.nonneg ((Y⁻¹*X) i 0))]

theorem compare_first (s : Controlled v C X) (t : Controlled v C Y)
    (h : Inside v C z) (j : Inside v C w)
    (k : v (X 0 0) ≤ 2 * v (Y 0 0))
    (eq : v (X.mulVec z 0) = v (Y.mulVec w 0)) : v (w 0) ≤ 8*v (z 0) := by
  apply le_of_mul_le_mul_left _ t.top
  linarith [t.lower j, s.first h, mul_le_mul_of_nonneg_right k h.1.le]

theorem two_entries (h : Inside v C z) (hc : 1 ≤ C) (i : Fin 2)
    (a : v (R i 1) ≤ C*v (R i 0) + 2*C)
    (b : v (R.mulVec z i) ≤ 8*v (z 0)) : ∀ j, v (R i j) ≤ 20*C := by
  have e := value_lower v (R i 0*z 0) (R i 1*z 1)
  rw [map_mul,map_mul] at e
  rw [vecEntry] at b
  have u : v (R i 0) ≤ 18 := by
    apply le_of_mul_le_mul_right _ h.1
    linarith [mul_le_mul_of_nonneg_right a (v.nonneg (z 1)),
      mul_le_mul_of_nonneg_left h.2 (v.nonneg (R i 0)), h.2]
  intro j
  fin_cases j
  · change v (R i 0) ≤ _
    linarith
  change v (R i 1) ≤ _
  linarith [mul_le_mul_of_nonneg_left u (zero_le_one.trans hc)]

theorem quotient (s : Controlled v C X) (t : Controlled v C Y)
    (u : Signed X) (g : Signed Y) (h : Inside v C z) (j : Inside v C w)
    (a : v (X 0 0) ≤ 2*v (Y 0 0)) (b : v (Y 0 0) ≤ 2*v (X 0 0))
    (eq : X.mulVec z = Y.mulVec w ∨ X.mulVec z = -Y.mulVec w) :
    mag v (Y⁻¹*X) ≤ 20*C := by
  have k : v (X.mulVec z 0) = v (Y.mulVec w 0) := by
    rcases eq with e|e <;> simp [e]
  have m := compare_first s t h j a k
  refine mag_le.mpr fun i => two_entries h s.big i (column s t u g b i) ?_
  have l := (j.le t.big i).trans m
  rw [← mulVec_mulVec]
  rcases eq with e|e <;> simpa only [e,mulVec_neg, mulVec_mulVec,adj g.ne,
    one_mulVec, Pi.neg_apply, v.map_neg] using l

end CutOverlaps.PlaceSelect
