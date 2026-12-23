import CutOverlaps.ClockPacketDraw
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open ProbabilityTheory

variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B}

theorem repeat_map {f : A → B} (p : MeasurePreserving f μ ν) (m : ℕ) :
    MeasurePreserving (fun w : Word A m => f ∘ w)
      (Measure.pi fun _ : Fin m => μ) (Measure.pi fun _ : Fin m => ν) := by
  let d := fun _ : Fin m => μ
  have ind : iIndepFun (fun (i : Fin m) (w : Word A m) => f (w i)) (Measure.pi d) :=
    iIndepFun_pi (μ := d) (X := fun _ => f) fun _ => p.measurable.aemeasurable
  have test (i : Fin m) : MeasurePreserving (fun w : Word A m => f (w i)) (Measure.pi d) ν :=
    p.comp (measurePreserving_eval d i)
  refine ⟨measurable_pi_lambda _ (fun i => (test i).measurable),?_⟩
  have h := (iIndepFun_iff_map_fun_eq_pi_map (fun i => (test i).measurable.aemeasurable)).mp ind
  simp_rw [(test _).map_eq] at h
  exact h

theorem row_pi (μ : Measure A) [IsProbabilityMeasure μ] (m : ℕ) :
    marginal (Line.bernoulli μ) m = Measure.pi fun _ : Fin m => μ := by
  let j : Fin m → ℤ := fun i => 0+(i.val:ℤ)
  have inj : Function.Injective j := by
    intro i k e
    apply Fin.ext
    exact_mod_cast add_left_cancel e
  have ind : iIndepFun (fun (i : ℤ) (x : Path A) => x i) (Line.independent μ) :=
    iIndepFun_infinitePi (P := fun _ : ℤ => μ) (X := fun _ => id)
      (fun _ => measurable_id)
  have q := iIndepFun.precomp inj ind
  have h := (iIndepFun_iff_map_fun_eq_pi_map
    (fun i => (measurable_pi_apply (j i)).aemeasurable)).mp q
  have eq (i : Fin m) :
      (Line.independent μ).map (fun x => x (j i)) = μ :=
    Measure.infinitePi_map_eval (fun _ : ℤ => μ) _
  simp_rw [eq] at h
  exact h

end DistinctPressure.PacketGain.Clock
