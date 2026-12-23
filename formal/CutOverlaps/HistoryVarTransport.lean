import CutOverlaps.HistoryVarMix

/-! Transfer a strict low-line test from one law to a second. A
common decoder for the complete maps, even when the two alphabets
are mixed freely, suffices. No decoder for the tested line is needed. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary
variable {K : Set ℂ} {Y Z : Type*} {t : ℝ}
    {μ : Measure A} [IsProbabilityMeasure μ] {ν : Measure B} [IsProbabilityMeasure ν]

theorem transport (c : Region q K) (real : q.real) (cap : t ≤ 2)
    (low : dimH K < ENNReal.ofReal t)
    (μ ν : Measure A) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (L : A → Y) (tag : A → Z) (ok : Recovers (onQuotient q.factor q.b ⊥) tag L)
    (left : t * (iid μ).chi q.factor ≤ entropy μ univ (label L) (label tag))
    (right : t * (iid ν).chi q.factor ≤ entropy ν univ (label L) (label tag))
    (first : (iid μ).score q.factor q.b V < t) :
    (iid ν).score q.factor q.b V < t := by
  have bot := mix_bound μ ν L tag ok (t := t) (fun ρ _ e => by
    rcases e with rfl | rfl
    · exact left
    · exact right) (fun _ => Law.chi_pos _ real)
  have h := c.forced (V := V) real cap low (mix μ ν) (fun i => mix_cont μ ν {i}) bot 0 1
  simp only [mix_start,mix_end] at h
  exact h first

omit [Nonempty A] [Nonempty B] in
theorem mapped_entropy (μ : Measure A) [IsProbabilityMeasure μ] (g : A → B)
    (L : B → Y) (tag : B → Z) :
    entropy (μ.map g) univ (label L) (label tag) =
      entropy μ univ (label (L ∘ g)) (label (tag ∘ g)) :=
  (read_entropy (measurable_of_finite g) μ (label L) (label tag)).symm

end CutOverlaps.History.Sets.Variation
