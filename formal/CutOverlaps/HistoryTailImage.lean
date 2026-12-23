import CutOverlaps.HistoryTailEntropy

/-! Acting with an independent finite record has the stated mixture
law. The record entropy is measured before pushing to the interval. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (P : A → Piece G)
    (μ : Measure unitInterval) [IsProbabilityMeasure μ]

def evaluate (z : A × unitInterval) := (P z.1).act z.2

omit [IsProbabilityMeasure μ] in
theorem eval_meas : Measurable (evaluate P) :=
  measurable_from_prod_countable_right (fun i => (act_continuous (P i)).measurable)

def image := (ν.prod μ).map (evaluate P)

instance image_prob : IsProbabilityMeasure (image ν P μ) :=
  Measure.isProbabilityMeasure_map (eval_meas P).aemeasurable

omit [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] in
theorem eval_map : MeasurePreserving (evaluate P) (ν.prod μ) (image ν P μ) :=
  ⟨eval_meas P,rfl⟩

def expect : Test G := fun g => ∑ i, ν.real {i} * g (P i)

theorem image_real {S : Set unitInterval} (mS : MeasurableSet S) :
    (image ν P μ).real S = expect ν P (fun U => μ.real (U.act ⁻¹' S)) := by
  rw [measureReal_def,image,Measure.map_apply (eval_meas P) mS,
    Measure.prod_apply (mS.preimage (eval_meas P)),lintegral_fintype]
  simp only [expect,measureReal_def]
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_mul,mul_comm]
  rfl

theorem record (μ : Measure unitInterval) [IsProbabilityMeasure μ] :
    H (ν.prod μ) ((Dictionary.label (id : A → A)).read measurable_fst) =
      Dictionary.price ν id := by
  have h : MeasurePreserving Prod.fst (ν.prod μ) ν := ⟨measurable_fst,Measure.fst_prod⟩
  exact pull h _

theorem Draw.preserved (p : Draw G) (fixed : stationary μ p.avg) :
    MeasurePreserving (evaluate p.piece) (p.ν.prod μ) μ := by
  have law : image p.ν p.piece μ = μ := by
    ext S mS
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    change (image p.ν p.piece μ).real S = μ.real S
    rw [image_real _ _ _ mS,fixed S mS]
    simp only [expect,p.weight,avg]
  exact ⟨eval_meas p.piece,law⟩

end CutOverlaps.History.Tail
