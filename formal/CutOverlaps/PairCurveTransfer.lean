import CutOverlaps.PairCurveBalls
import CutOverlaps.PairCurveExponent

/-! Pull the original-source formula back by an analytic chart
without assuming a bounded original domain. Equality of maps
and the exponent are both measured on the original system. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts RealMultipliers
namespace CutOverlaps.Curve
open Components History

variable {A : Type*} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {Ω U : Set ℂ} {f g : A → ℂ → ℂ} {h k : ℂ → ℂ}

theorem transfer (F : OpenFamily Ω f) (G : OpenFamily U g) (C : Chart Ω U h k)
    (eq : ∀ i, ∀ z ∈ Ω, g i (h z) = h (f i z)) (p : Process A)
    {d : ℝ} (nn : 0 ≤ d) (source : SourceConclusion U g p d) :
    SourceConclusion Ω f p d := by
  intro o ho
  obtain ⟨u⟩ := coding F ho
  obtain ⟨v⟩ := coding G (C.forward ho)
  obtain ⟨_,_,_,pos,R,rate,dim⟩ := source _ (C.forward ho)
  rw [Coding.exponent u F G C eq v ho] at pos dim
  rw [←labels F C eq] at rate
  refine ⟨u.limit,u.meas,u.mem,pos,R,rate,?_⟩
  have nonneg : 0 ≤ R := ge_of_tendsto rate (Eventually.of_forall fun _ =>
    div_nonneg (Cells.entropy_nonneg _ MeasurableSet.univ _ _) (Nat.cast_nonneg _))
  obtain ⟨B,pb,bounds⟩ := Coding.metric C u
  have point := Coding.point_eq F C eq u v ho
  refine transport v.meas u.meas pb ?_ ?_ (le_min nn (div_nonneg nonneg pos.le)) dim.pointwise
  · intro x y
    rw [point,point]
    exact (bounds _ (u.point y) _ (u.point x)).2
  intro x y
  rw [point,point]
  exact (bounds _ (u.point y) _ (u.point x)).1

end CutOverlaps.Curve