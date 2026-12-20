import TangentChains.SharpTest
import ChainOptima.Positive.Dimensions

/-! The unbounded-core example has minimum formula length exactly n.
All assertions use actual models of finite measures. -/

noncomputable section
namespace TangentChains

open ChainOptima.Positive ChainOptima.Obstruction
open scoped Classical

variable {E α ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace α] [PartialOrder α] {C : Family E α}

theorem formula_surjection {g : ι → E →ₗ[ℝ] ℝ} (hg : C.formula g)
    {e : κ → ι} (he : Function.Surjective e) : C.formula (g ∘ e) := by
  refine ⟨fun i => hg.1 (e i),?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := hg.2 p hp
  obtain ⟨j,rfl⟩ := he i
  exact ⟨j,hi⟩

namespace Marked

variable {n : ℕ} {k : Fin n}

theorem all_covered_iff [Fintype ι] (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    AllCovered (lifted k) ι ↔ Fintype.card ι < n :=
  (stable_iff_all (cone_hyp k) (full_span k)).symm.trans (stable_iff hn hk)

theorem all_bounded_iff [Fintype ι] (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    AllBounded (lifted k) ι ↔ Fintype.card ι < n :=
  (stable_iff_sizes (cone_hyp k) (full_span k)).symm.trans (stable_iff hn hk)

theorem formula_length (hn : 2 ≤ n) (hk : k.val + 1 = n) :
    ∃ C : Family (Space n) Node, C.cone = lifted k ∧
      Function.Injective (fun p => fun x => C.mass {x} p) ∧ Set.InjOn C.law (lifted k) ∧
      ¬C.boundedCores C.cone ∧ ¬BoundedSizes C ∧ ¬C.uniformMargin ∧
      ∀ m : ℕ, (∃ g : Fin m → Space n →ₗ[ℝ] ℝ, C.formula g) ↔ n ≤ m := by
  obtain ⟨C,g,he,hi,hl,hg,hc,hb⟩ := lifted_example k hn
  refine ⟨C,he,hi,hl,hc,hb,fun hm => hc (C.margin_cores hm),?_⟩
  intro m
  constructor
  · rintro ⟨f,hf⟩
    by_contra! hm
    have ha : AllCovered (lifted k) (Fin m) :=
      (all_covered_iff hn hk).mpr (by simpa using hm)
    exact hc (ha Node C he f hf)
  intro hm
  letI : Nonempty (Fin n) := ⟨k⟩
  have hmn : Fintype.card (Fin n) ≤ Fintype.card (Fin m) := by simpa using hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hmn
  exact ⟨_,formula_surjection hg (Function.invFun_surjective e.injective)⟩

end Marked
end TangentChains
