import TangentChains.SharpExample
import TangentChains.UniversalMargins

/-! The same cone has both sharp counterexamples of Section 9.
In the second counterexample all optimal positive cores are
supported on one finite antichain. -/

noncomputable section
namespace TangentChains.Marked

open ChainOptima.Positive ChainOptima.Obstruction
open scoped Classical

variable {ι : Type*} {n : ℕ} {k : Fin n}

theorem all_margins_iff [Fintype ι] (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    AllMargins (lifted k) ι ↔ Fintype.card ι < n :=
  (domination_iff_all (cone_hyp k) (full_span k)).symm.trans (domination_iff hn hk)

theorem covered_margins_iff [Fintype ι] (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    CoveredMargins (lifted k) ι ↔ Fintype.card ι < n :=
  (domination_iff_covered (cone_hyp k) (full_span k)).symm.trans (domination_iff hn hk)

theorem thin_margins_iff [Fintype ι] (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    ThinMargins (lifted k) ι ↔ Fintype.card ι < n :=
  (domination_iff_thin (cone_hyp k) (full_span k)).symm.trans (domination_iff hn hk)

theorem antichain_formula_length (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    ∃ C : Family (Space n) Node, C.cone = lifted k ∧
      Function.Injective (fun p => fun x => C.mass {x} p) ∧ Set.InjOn C.law (lifted k) ∧
      AntichainCores C ∧ C.boundedCores C.cone ∧ ¬C.uniformMargin ∧
      ∀ m : ℕ, (∃ g : Fin m → Space n →ₗ[ℝ] ℝ, C.formula g) ↔ n ≤ m := by
  have hd : ¬DominationFor (lifted k) (Fin n) := fun h =>
    lifted_unstable k hn h.stable
  obtain ⟨C,g,he,hi,hl,hg,ha,hc⟩ := domination_example (cone_hyp k) (full_span k) hd
  refine ⟨C,he,hi,hl,ha,ha.covered,hc,?_⟩
  intro m
  constructor
  · rintro ⟨f,hf⟩
    by_contra! hm
    have hh : AllMargins (lifted k) (Fin m) :=
      (all_margins_iff hn hk).mpr (by simpa using hm)
    exact hc (hh Node C he f hf)
  intro hm
  letI : Nonempty (Fin n) := ⟨k⟩
  have hmn : Fintype.card (Fin n) ≤ Fintype.card (Fin m) := by simpa using hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmn
  exact ⟨_,formula_surjection hg (Function.invFun_surjective e.injective)⟩

end TangentChains.Marked
