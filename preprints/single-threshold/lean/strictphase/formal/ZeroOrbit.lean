import Annulus
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section
namespace FlagRecovery.Barrier
open Finset

namespace Irreducible

open Filter Topology

variable {V I S : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A compactness argument only in the finite-dimensional representation.
    No topology or measurable structure on the original states is required. -/
theorem annulus_of_minimizers (T : I → V →ₗ[ℝ] V) (m : S → I → S)
    (H : S → ℝ) (v : S → V) (δ : S → I → ℝ)
    {l L : ℝ} (hl : 0 < l) (b : ∀ s, l ≤ ‖v s‖ ∧ ‖v s‖ ≤ L)
    (cocycle : ∀ s i, T i (v s) = Real.exp (δ s i) • v (m s i))
    (small : ∃ u : ℕ → S, Tendsto (fun n => H (u n)) atTop (𝓝 0))
    (push : ∀ i (u : ℕ → S), Tendsto (fun n => H (u n)) atTop (𝓝 0) →
      Tendsto (fun n => H (m (u n) i)) atTop (𝓝 0) ∧
      Tendsto (fun n => δ (u n) i) atTop (𝓝 0)) :
    ∃ X, Annulus X ∧ ∀ i, Set.MapsTo (T i) X X := by
  let Y : Set V := {x | ∃ u : ℕ → S, Tendsto (fun n => H (u n)) atTop (𝓝 0) ∧
    Tendsto (fun n => v (u n)) atTop (𝓝 x)}
  have ne : Y.Nonempty := by
    letI : ProperSpace V := FiniteDimensional.proper ℝ V
    obtain ⟨u,hu⟩ := small
    have mem (n : ℕ) : v (u n) ∈ Metric.closedBall (0:V) L := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (b _).2
    obtain ⟨x,_,j,hj,lim⟩ := (isCompact_closedBall (0:V) L).tendsto_subseq
      (x := fun n => v (u n)) mem
    exact ⟨x,u ∘ j,hu.comp hj.tendsto_atTop,lim⟩
  have bounds : closure Y ⊆ {x | l ≤ ‖x‖} ∩ {x | ‖x‖ ≤ L} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    rintro x ⟨u,_,hu⟩
    exact ⟨ge_of_tendsto hu.norm (Eventually.of_forall fun _ => (b _).1),
      le_of_tendsto hu.norm (Eventually.of_forall fun _ => (b _).2)⟩
  refine ⟨closure Y, ⟨ne.mono subset_closure,isClosed_closure,l,L,hl,fun _ h => bounds h⟩, ?_⟩
  intro i
  refine Set.MapsTo.closure ?_ (T i).continuous_of_finiteDimensional
  rintro x ⟨u,hu,hx⟩
  obtain ⟨hu',hd⟩ := push i u hu
  refine ⟨fun n => m (u n) i,hu',?_⟩
  have ht := hd.neg.rexp.smul (((T i).continuous_of_finiteDimensional.tendsto x).comp hx)
  simpa only [neg_zero, Real.exp_zero, one_smul, Function.comp_def, cocycle, smul_smul,
    ← Real.exp_add, neg_add_cancel] using ht

end Irreducible
end FlagRecovery.Barrier
