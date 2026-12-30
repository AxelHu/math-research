module
public import ChainComparison.Cut

/-!
# A common basis of two arbitrary finite flags
-/

@[expose] public section

namespace PhasePrices.ChainComparison
noncomputable section

namespace Flags
open Submodule
variable {k E : Type*} [Field k] [AddCommGroup E] [Module k E]
  {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]

/-- The predicate includes partial bases inside H, so that adjoining
a single simultaneous coordinate becomes a clean induction step. -/
def SpansAt (H : Submodule k E) (S : Set E) (U : Submodule k E) : Prop :=
  H ⊓ U ≤ span k (S ∩ (U : Set E))

lemma enlarge {H N : Submodule k E} {S : Set E} {v : E} (hv : v ∈ H)
    (hc : ∀ x : E, ∃ a : k, x - a • v ∈ N)
    {U : Submodule k E} (hc' : v ∈ U ∨ H ⊓ U ≤ N)
    (hs : SpansAt (H ⊓ N) S U) : SpansAt H (insert v S) U := by
  have hm : span k (S ∩ (U : Set E)) ≤ span k (insert v S ∩ (U : Set E)) :=
    span_mono (Set.inter_subset_inter_left _ (Set.subset_insert _ _))
  intro x hx
  rcases hc' with hu|hu
  · obtain ⟨a,ha⟩ := hc x
    have h₁ := H.sub_mem hx.1 (H.smul_mem a hv)
    have h₂ := U.sub_mem hx.2 (U.smul_mem a hu)
    have hx' := hm (hs (show x - a • v ∈ (H ⊓ N) ⊓ U from ⟨⟨h₁,ha⟩,h₂⟩))
    have hv' : v ∈ span k (insert v S ∩ (U : Set E)) :=
      subset_span ⟨Set.mem_insert v S,hu⟩
    simpa only [sub_add_cancel] using add_mem hx' (smul_mem _ a hv')
  · exact hm (hs ⟨⟨hx.1,hu hx⟩,hx.2⟩)

theorem inside [FiniteDimensional k E]
    {U : α → Submodule k E} (hU : Monotone U)
    {V : β → Submodule k E} (hV : Monotone V) (H : Submodule k E) :
    ∃ S : Set E, S ⊆ H ∧ LinearIndepOn k id S ∧ H ≤ span k S ∧
      (∀ i, SpansAt H S (U i)) ∧ ∀ j, SpansAt H S (V j) := by
  induction H using (measure (fun L : Submodule k E => Module.finrank k L)).wf.induction with
  | h H ih =>
    by_cases hH : H = ⊥
    · subst H
      refine ⟨∅,Set.empty_subset _,linearIndepOn_empty _ _,bot_le,?_,?_⟩ <;>
        simp [SpansAt]
    obtain ⟨v,hv,hne,h₁⟩ := early H hH hU
    obtain ⟨L,hL,h₂⟩ := late hne hV
    obtain ⟨N,hl,hn,hc⟩ := cut hL
    have hd : H ⊓ N < H := lt_of_le_not_ge inf_le_left (fun h => hn (h hv).2)
    obtain ⟨S,hS,hind,hsp,hu,hw⟩ := ih _ (finrank_lt_finrank_of_lt hd)
    refine ⟨insert v S,Set.insert_subset hv (fun x hx => (hS hx).1),?_,?_,?_,?_⟩
    · apply hind.insert
      rw [Set.image_id]
      exact fun h => hn (span_le.mpr (show S ⊆ N from fun _ hx => (hS hx).2) h)
    · have he := enlarge hv hc (U := ⊤) (Or.inl mem_top)
        (S := S) (by simpa [SpansAt] using hsp)
      simpa [SpansAt] using he
    · exact fun i => enlarge hv hc ((h₁ i).imp_right fun h => h.le.trans bot_le) (hu i)
    · exact fun j => enlarge hv hc
        ((h₂ j).imp_right fun h => inf_le_right.trans (h.trans hl)) (hw j)

end Flags

end
end PhasePrices.ChainComparison
