import DistinctPressure.DirectGreedy
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

/-!
An almost-sure avoidance result for limiting frames gives actual finite
word markers. Normalized frames may be used whenever the normalization
preserves the spans of the unnormalized pullbacks.
-/

namespace DistinctPressure

variable {V J W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite J]

/-- The finite frame of a limit subspace can be approximated by an actual
frame avoiding a prescribed finite dimensional test space. -/
theorem disjoint_frame_of_closure
    (B : W → J → V) (f : J → V) (hlim : f ∈ closure (range B))
    (hl : LinearIndependent ℝ f) (E : Submodule ℝ V) (hE : FiniteDimensional ℝ E)
    (hd : Disjoint E (Submodule.span ℝ (range f))) :
    ∃ w, LinearIndependent ℝ (B w) ∧ Disjoint E (Submodule.span ℝ (range (B w))) := by
  let b := E.subtype ∘ (finBasis ℝ E)
  have hb : LinearIndependent ℝ b :=
    (finBasis ℝ E).linearIndependent.map' _ (Submodule.ker_subtype _)
  have hspan : Submodule.span ℝ (range b) = E := by
    unfold b
    rw [range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let O := {g : J → V | LinearIndependent ℝ (Sum.elim b g)}
  have hopen : IsOpen O := by
    have hc : Continuous (fun g : J → V => Sum.elim b g) := by
      apply continuous_pi
      rintro (i|j)
      · exact continuous_const
      · exact continuous_apply j
    exact isOpen_setOf_linearIndependent.preimage hc
  have hmem : f ∈ O := hb.sum_type hl (hspan.symm ▸ hd)
  obtain ⟨_, hv, w, rfl⟩ := mem_closure_iff.mp hlim O hopen hmem
  have hu : LinearIndependent ℝ (Sum.elim b (B w)) := hv
  obtain ⟨_, hw, hw'⟩ := linearIndependent_sum.mp hu
  refine ⟨w, hw, ?_⟩
  rw [← hspan]
  exact hw'

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Arbitrarily large finite direct sums, with injective choice of markers.
The index type W can be the set of all positive words of length at least
any prescribed threshold. The closure assumption concerns normalized
frames, and does not assume avoidance by any finite word. -/
theorem StationaryFamily.exists_independent_markers [Nonempty J]
    {T : ι → V →ₗ[ℝ] V} {p : ι → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {L : Ω → Submodule ℝ V} (h : StationaryFamily T p μ L)
    (ht : ∀ i, Function.Injective (T i)) (hf : NoFiniteInvariant T)
    (hp : ∀ i, 0 < p i) (hp₁ : ∑ i, p i = 1)
    (B : W → J → V)
    (hlim : ∀ᵐ ω ∂μ, ∃ f ∈ closure (range B), LinearIndependent ℝ f ∧
      Submodule.span ℝ (range f) = L ω) (s : ℕ) :
    ∃ b : Fin s → W, Function.Injective b ∧ (∀ i, LinearIndependent ℝ (B (b i))) ∧
      iSupIndep (fun i => Submodule.span ℝ (range (B (b i)))) := by
  let U : W → Submodule ℝ V := fun w => Submodule.span ℝ (range (B w))
  have hfin (w) : FiniteDimensional ℝ (U w) :=
    FiniteDimensional.span_of_finite _ (finite_range _)
  have hchoose (E : Submodule ℝ V) (hE : FiniteDimensional ℝ E) :
      ∃ w, LinearIndependent ℝ (B w) ∧ Disjoint E (U w) := by
    obtain ⟨ω, hd, f, hc, hl, heq⟩ :=
      ((h.ae_disjoint ht hf hp hp₁ E hE).and hlim).exists
    rw [← heq] at hd
    exact disjoint_frame_of_closure B f hc hl E hE hd
  obtain ⟨b, hl, hi⟩ := choose_independent_subspaces U
    (fun w => LinearIndependent ℝ (B w)) hfin hchoose s
  refine ⟨b, ?_, hl, hi⟩
  have hne (i) : U (b i) ≠ ⊥ := by
    intro hz
    obtain ⟨j⟩ := ‹Nonempty J›
    exact (hl i).ne_zero j (Submodule.span_eq_bot.mp hz _ (mem_range_self j))
  intro i j hij
  exact hi.injective hne (congrArg U hij)

end DistinctPressure
