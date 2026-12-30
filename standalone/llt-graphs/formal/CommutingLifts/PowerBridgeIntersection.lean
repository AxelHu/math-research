module
public import CommutingLifts.PowerBridgeUniversal

/-!
# A principal intersection for rectangular rank-one arrays over arbitrary commutative rings
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PowerBridge

open Finset
open scoped Classical

namespace Charts

open MvPolynomial Corner

variable {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] (M : ι → κ → R)

theorem entry (w : R) (hw : w ∈ entries M) : C w ∈ entries (coeffs M) := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
  rw [map_sum]
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨fun ij => C (c ij), ?_⟩
  simp only [map_mul, coeffs]

omit [Fintype ι] [Fintype κ] in
theorem minors (h : rankOne M) : rankOne (coeffs M) := by
  intro i j a b
  simp only [coeffs, ← map_mul, h i j a b]

theorem mod_pair (w z : R) (hm : z ∈ entries M)
    (hz : ∀ c, z*c ∈ Ideal.span {w} → c ∈ Ideal.span {w})
    (p : Space ι κ R) (hp : pairing M * p ∈ Ideal.span {C w}) :
    p ∈ Ideal.span {C w} := by
  refine Corner.regular (coeffs M) U V _ (C z) (entry M z hm) (mod_regular w z hz)
    ?_ ?_ p hp
  · intro j i t ht
    exact Shift.force _ (translate (Sum.inl i)) (constant _) (along_constant _ w)
      _ _ t (left_var M i j) ht
  · intro j t ht
    exact Shift.force _ (translate (Sum.inr j)) (constant _) (along_constant _ w)
      _ _ t (pair_var M j) ht

/-- Regularity of the universal pairing needs only one regular element in the
entry ideal. No rank condition is required. -/
theorem pairing_regular (w : R) (hm : w ∈ entries M) (hw : ∀ x y, w*x = w*y → x = y)
    (p : Space ι κ R) (hp : pairing M * p = 0) : p = 0 := by
  have hr : ∀ c, w*c ∈ Ideal.span {(0 : R)} → c ∈ Ideal.span {(0 : R)} := by
    simp
    intro c hc
    exact hw _ _ (by rw [hc, mul_zero])
  have h := mod_pair M 0 w hm hr p (by simp [hp])
  simpa using h

/-- Equality of the row/column intersection with the principal pairing ideal,
including nonreduced coefficient rings. -/
theorem intersection (h : rankOne M) (w z : R) (hm : w ∈ entries M) (hn : z ∈ entries M)
    (hw : ∀ x y, w*x = w*y → x = y)
    (hz : ∀ c, z*c ∈ Ideal.span {w} → c ∈ Ideal.span {w}) :
    Ideal.span (Set.range (left M)) ⊓ Ideal.span (Set.range (right M)) =
      Ideal.span {pairing M} := by
  refine principal (coeffs M) U V (minors M h) ?_ (C w) (entry M w hm)
    (exchange _ _ (inject w hw) (mod_pair M w z hn hz))
  intro j i t ht
  exact Shift.force _ (translate (Sum.inl i)) (constant _) (fix_right M i)
    _ _ t (left_var M i j) ht

end Charts

end PowerBridge

end
end CommutingLifts
