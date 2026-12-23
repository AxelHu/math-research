import CutOverlaps.PlaceSelectFieldDegree
import CutOverlaps.PlaceSelectFieldComplete
import Mathlib.Data.Finsupp.Encodable

noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools

theorem count_poly (K : Type) [CommRing K] [Countable K] : Countable (Polynomial K) :=
  (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective).countable

theorem infinity {K : Type} [Field K] [Countable K]
    (u : Polynomial K →+* ℂ) (hu : Function.Injective u) :
    ∃ a : AbsoluteValue ℂ ℝ, IsNonarchimedean a ∧
      ∀ p : Polynomial K, p ≠ 0 → a (u p) = 2 ^ p.natDegree := by
  letI := count_poly K
  let v := algebraMap (Polynomial K) (RatFunc K)
  have many : ∃ x, 1 < degree K x := by
    refine ⟨v Polynomial.X,?_⟩
    unfold v
    rw [degree_of_poly K Polynomial.X_ne_zero]
    simp
  obtain ⟨a,h,eq⟩ := transport_value (degree K) (size_ultra K) many u v hu
    (IsFractionRing.injective _ _)
  exact ⟨a,h,fun p n => (eq p).trans (degree_of_poly K n)⟩

end CutOverlaps.PlaceSelect.FieldTools
