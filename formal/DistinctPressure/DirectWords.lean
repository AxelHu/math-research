import DistinctPressure.DirectTogether

/-!
Finite word direct sums on a one-sided Bernoulli stream.

The frame at a path is given in normalized coordinates. Prepending a letter
pulls back its span. Independent paths can be fixed before choosing the
common length of all the finite markers.
-/

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

namespace DistinctPressure

variable {V ι J : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Fintype ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype J] [Nonempty J]

/-- The finite markers use the first n + 1 letters, from the innermost
letter onwards. Their joint family is independent for every sufficiently
large common length. There is no stationarity assumption on a finite set
of subspaces. -/
theorem independent_bernoulli_words
    (p : Measure ι) [IsProbabilityMeasure p] (hp : ∀ i, 0 < p.real {i})
    (T : ι → V →ₗ[ℝ] V) (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    (F : (ℕ → ι) → J → V) (hc : Continuous F)
    (hframe : ∀ ω, LinearIndependent ℝ (F ω))
    (hstep : ∀ i ω, Submodule.span ℝ (range (F (prependLetter (i, ω)))) =
      (Submodule.span ℝ (range (F ω))).map (T i))
    (B : ∀ n : ℕ, (Fin (n + 1) → ι) → J → V)
    (hlim : ∀ ω, Tendsto (fun n => B n (fun k => ω k)) atTop (𝓝 (F ω)))
    (s : ℕ) :
    ∃ a : Fin s → ℕ → ι, ∀ᶠ n in atTop,
      let b := fun i (k : Fin (n + 1)) => a i k
      Function.Injective b ∧
      iSupIndep (fun i => Submodule.span ℝ (range (B n (b i)))) ∧
      LinearIndependent ℝ (fun z : Fin s × J => B n (b z.1) z.2) := by
  have hstat := stationaryFamily_of_prepend (prependLetter_preserving p) T hc hstep
  let A := fun (n : ℕ) (ω : ℕ → ι) => B n (fun k => ω k)
  obtain ⟨a, _, ha⟩ := hstat.eventually_independent_frames ht hf hp
    (atom_weights_sum p) (Eventually.of_forall hframe) A hlim s
  refine ⟨a, ?_⟩
  filter_upwards [ha] with n hn
  let b := fun i (k : Fin (n + 1)) => a i k
  have hu : LinearIndependent ℝ (fun z : Fin s × J => B n (b z.1) z.2) := hn
  refine ⟨?_, (independent_frames_iff _).mp hu |>.2, hu⟩
  intro i j hij
  obtain ⟨u⟩ := ‹Nonempty J›
  exact congrArg Prod.fst (hu.injective (a₁ := (i,u)) (a₂ := (j,u))
    (congrArg (fun x => B n x u) hij))

end DistinctPressure
