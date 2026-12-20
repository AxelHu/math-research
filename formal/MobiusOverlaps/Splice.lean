import MobiusOverlaps.Uniform

/-! A cut is an actual concatenation of two independent copies of
a two-sided process. Cut positions may be arbitrary integers. -/

noncomputable section
open MeasureTheory ProbabilityTheory
namespace MobiusOverlaps.Cuts

abbrev Path (A : Type*) := ℤ → A

variable {A : Type*} [MeasurableSpace A]

def shift (b : ℤ) (x : Path A) : Path A := fun i => x (i+b)

def splice (b : ℤ) (x : Path A × Path A) : Path A :=
  fun j => if j < b then x.1 j else x.2 j

theorem measurable_shift (b : ℤ) : Measurable (shift (A := A) b) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i+b)

theorem measurable_splice (b : ℤ) : Measurable (splice (A := A) b) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j < b
  · simp only [splice,h,if_true]
    exact (measurable_pi_apply j).comp measurable_fst
  · simp only [splice,h,if_false]
    exact (measurable_pi_apply j).comp measurable_snd

def joint (p : Measure (Path A)) (b : ℤ) := (p.prod p).map (splice b)

instance joint_probability (p : Measure (Path A)) [IsProbabilityMeasure p] (b : ℤ) :
    IsProbabilityMeasure (joint p b) :=
  Measure.isProbabilityMeasure_map (measurable_splice b).aemeasurable

structure Process (A : Type*) [MeasurableSpace A] where
  law : Measure (Path A)
  prob : IsProbabilityMeasure law
  stationary : ∀ b : ℤ, law.map (shift b) = law
  cut : joint law 0 ≪ law

attribute [instance] Process.prob

namespace Process

variable (p : Process A)

theorem shift_joint (b : ℤ) : (joint p.law 0).map (shift (-b)) = joint p.law b := by
  have invariant : (p.law.prod p.law).map (Prod.map (shift (-b)) (shift (-b))) = p.law.prod p.law := by
    rw [←Measure.map_prod_map p.law p.law (measurable_shift (-b)) (measurable_shift (-b)),
      p.stationary]
  have ident : shift (-b) ∘ splice 0 =
      (splice b ∘ Prod.map (shift (-b)) (shift (-b)) : Path A × Path A → Path A) := by
    funext x j
    simp [shift,splice,show j + -b < 0 ↔ j < b by omega]
  rw [joint,joint,Measure.map_map (measurable_shift _) (measurable_splice _),ident,
    ←Measure.map_map (measurable_splice _) ((measurable_shift _).prodMap (measurable_shift _)),
    invariant]

theorem one_cut {ι : Type*} (b : ι → ℤ) :
    Uniformly (fun _ => p.law) (fun i => joint p.law (b i)) := by
  intro η hη
  obtain ⟨D,hD,a⟩ := truncate p.cut hη
  refine ⟨D,hD,fun i => ?_⟩
  have h := a.map (measurable_shift (-(b i)))
  rwa [p.stationary,p.shift_joint] at h

end Process
end MobiusOverlaps.Cuts
