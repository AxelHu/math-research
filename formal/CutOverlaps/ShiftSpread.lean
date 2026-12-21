import CutOverlaps.ShiftPoint

/-! Each conditional branch receives its distance
budget by restricting a single function of the original
atom. The same function handles every branch. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Narrow

variable {Ω E K : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [PseudoMetricSpace E] [Fintype K] (μ : Measure Ω) [IsFiniteMeasure μ]
    (b : Dyadic.Chart E K) (p : Law E) (index : Ω → Fin p.size) (n : ℕ)

def allocation : Bill Ω :=
  Bill.reading μ (fun x => reserve b p n (index x)) (fun x => reserve_nn b p n (index x))

theorem allocate (C : Set Ω)
    (side : ∀ k, thin (fun x => b.atCoord k (p.value (index x))) (size n) C) :
    (2:ℝ)^n*spread μ C (fun x => p.value (index x)) ≤
      2*μ.real C*allocation μ b p index n C := by
  obtain ⟨θ,h⟩ := vector b _ side
  exact compare μ C _ _ (fun x => reserve b p n (index x))
    (fun x hx y hy => anchor b p n _ _ θ (h x hx y hy))

theorem allocation_total (push : MeasurePreserving index μ p.mass) :
    allocation μ b p index n univ = b.ordinary p n := by
  change (∫ x in univ, reserve b p n (index x) ∂μ) = _
  rw [setIntegral_univ]
  have h : (∫ i, reserve b p n i ∂μ.map index) = ∫ x, reserve b p n (index x) ∂μ :=
    integral_map push.measurable.aemeasurable
      (Integrable.of_finite (f := reserve b p n)).aestronglyMeasurable
  rw [←h,push.map_eq,p.integrate,reserve_average]

end CutOverlaps.Dictionary.Narrow
