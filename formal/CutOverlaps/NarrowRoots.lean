import CutOverlaps.NarrowBill

/-! The geometric mean of two event costs is again
a cost of the same kind. This absorbs the averaging
over all nodes of a test round. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Dictionary.Narrow.Bill

variable {Ω : Type*}

theorem joint {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (x*u) + Real.sqrt (y*v) ≤ Real.sqrt ((x+y)*(u+v)) := by
  rw [Real.sqrt_mul hx,Real.sqrt_mul hy,Real.sqrt_mul (add_nonneg hx hy)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (add_nonneg hx hy),Real.sq_sqrt (add_nonneg hu hv)]
  have same :
      (Real.sqrt x*Real.sqrt u + Real.sqrt y*Real.sqrt v)^2 +
      (Real.sqrt x*Real.sqrt v - Real.sqrt y*Real.sqrt u)^2 =
      ((Real.sqrt x)^2 + (Real.sqrt y)^2) * ((Real.sqrt u)^2 + (Real.sqrt v)^2) := by
    ring
  rw [Real.sq_sqrt hx,Real.sq_sqrt hy,Real.sq_sqrt hu,Real.sq_sqrt hv] at same
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans_eq same

def root (B D : Bill Ω) : Bill Ω where
  cost C := Real.sqrt (B C * D C)
  nn _ := Real.sqrt_nonneg _
  join C A := by
    refine (joint (B.nn _) (B.nn _) (D.nn _) (D.nn _)).trans (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul (B.join C A) (D.join C A)
      (add_nonneg (D.nn _) (D.nn _)) (B.nn C)

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]

def reading (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Bill Ω where
  cost C := ∫ x in C, f x ∂μ
  nn _ := integral_nonneg hf
  join C A := by
    have same : (C ∩ A) ∪ (C ∩ Aᶜ) = C := by ext; simp
    have disj : Disjoint (C ∩ A) (C ∩ Aᶜ) :=
      disjoint_left.mpr fun _ h g => g.2 h.2
    have hi : Integrable f μ := Integrable.of_finite
    rw [←setIntegral_union disj (Set.toFinite _).measurableSet
      hi.integrableOn hi.integrableOn,same]

end CutOverlaps.Dictionary.Narrow.Bill
