import CutOverlaps.HistoryScanSample
import CutOverlaps.HistoryScanPhysical

/-! Bounded probes return to the actual coding law with only
a scale-dependent rounding charge. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A) [Fintype A] (p : Normal F K D I V i r)

open Step.Plane

theorem sample_integral (L : ℕ) (f : GridPoint → ℝ) :
    (∫ y, f (pairDigit L (samplePoint q p L y)) ∂sampleLaw q p L) =
      ∫ x, f (idx q p L x) ∂q.paths := by
  have mf : Measurable (fun y => f (pairDigit L (samplePoint q p L y))) :=
    measurable_of_countable _
  rw [sampleLaw,integral_map (atIndex_meas q p L).aemeasurable mf.aestronglyMeasurable]
  simp only [sample_same q p L le_rfl]
  rfl

def move (a : ℂ) (g : ℂ → ℝ) (x : ℂ) := g (x+a) - g x

theorem Test.integrable {s : ℝ} {g : ℂ → ℝ} (t : Test s g) (a : ℂ)
    {B : Type*} [MeasurableSpace B] {μ : Measure B} [IsProbabilityMeasure μ]
    {z : B → ℂ} (m : Measurable z) :
    Integrable (fun x => move a g (z x)) μ := by
  refine Integrable.of_bound
    ((t.continuous.measurable.comp (m.add_const a)).sub
      (t.continuous.measurable.comp m)).aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,move]
  have h := t.bound (z x+a)
  have b := t.bound (z x)
  exact abs_le.mpr ⟨by linarith only [h.1,b.2],by linarith only [h.2,b.1]⟩

theorem probe_transfer {L k : ℕ} (ok : k ≤ L) {g : ℂ → ℝ} {f : GridPoint → ℝ}
    (t : Test (period (L-k)) g) (read : ∀ z, g (anchor L z) = f z) (b : GridPoint) :
    response (sampleLaw q p L) (fun y => pairDigit L (samplePoint q p L y)) f b -
      response (sampleLaw q p L) (fun y => pairDigit L (samplePoint q p L y)) f 0 ≤
      (∫ x, move (anchor L b) g (shifted q p x) ∂q.paths) + 8*period k := by
  have it : ∀ (H : GridPoint → ℝ), Integrable (fun x => H (idx q p L x)) q.paths := by
    intro H
    have known : (q.location p L).Known (fun x => H (idx q p L x)) :=
      fun x y h => congrArg H (idx_known q p L x y h)
    exact known.integrable _
  have m : Measurable (shifted q p) := (q.measurable p).add_const _
  unfold response
  rw [sample_integral q p L (fun i => f (i+b)),sample_integral q p L (fun i => f (i+0)),
    ←integral_sub (it (fun i => f (i+b))) (it (fun i => f (i+0)))]
  have e : (8:ℝ) * period k = ∫ _ : Path q.R, 8*period k ∂q.paths := by simp
  rw [e,←integral_add (t.integrable (anchor L b) m) (integrable_const _)]
  refine integral_mono (f := fun x => f (idx q p L x+b) - f (idx q p L x+0))
    (g := fun x => move (anchor L b) g (shifted q p x) + 8*period k)
    ((it (fun i => f (i+b))).sub (it (fun i => f (i+0))))
    ((t.integrable (anchor L b) m).add (integrable_const (8*period k))) ?_
  intro x
  exact rounded ok t read (shifted q p x) b

end CutOverlaps.History.Sets.Scan
