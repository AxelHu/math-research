import ChainOptima.ChainFinite

/-! Quantitative truncation to a finite set of vertices. Applied to a
chain, the gain over its trace on the finite set is bounded by a fixed
fraction of its optimality defect. -/

noncomputable section
namespace ChainOptima

open SharpChain
open scoped Classical

variable {α ι : Type*} [PartialOrder α] {A : Set α} {W : ι → α → ℝ}
    {F U T : Finset α} {f : α → ℝ} {L : ℝ}

def Captures (F : Finset α) (L : ℝ) (f : α → ℝ) : Prop :=
  ∀ U : Finset α, LinearSet U → ∃ T ⊆ F, LinearSet T ∧
    (∑ x ∈ U, f x) + (L-1) * (∑ x ∈ U \ F, f x) ≤ ∑ x ∈ T, f x

theorem ChainFiniteOn.capture (hA : ChainFiniteOn A) (S : Finset ι)
    (hw : ∀ i, Controlled (chainsIn A) (W i)) (hL : 1 ≤ L) :
    ∃ F : Finset α, ∀ a : ι → ℝ, (∀ x, 0 ≤ spanValue S W a x) →
      (∀ x, 0 < spanValue S W a x → x ∈ A) → Captures F L (spanValue S W a) := by
  obtain ⟨F,hF⟩ := system_reduction hA.system S hw hL
  refine ⟨F,?_⟩
  intro a ha hs U hU
  let f := spanValue S W a
  have hP : positiveCore f U ∈ chainsIn A :=
    ⟨(positiveCore_mem hU).1,fun x hx => hs x (Finset.mem_filter.mp hx).2⟩
  obtain ⟨T,hT,ht,hc⟩ := hF a ha _ hP
  refine ⟨T,ht,hT.1,?_⟩
  rw [← boost_sum]
  refine le_trans (le_of_eq ?_) hc
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro x hx hn
  have hz : f x = 0 := le_antisymm
    (le_of_not_gt fun hp => hn (Finset.mem_filter.mpr ⟨hx,hp⟩)) (ha x)
  change boost F L f x = 0
  simp [boost,hz]

theorem Captures.maximize (h : Captures F L f) :
    ∃ T ⊆ F, LinearSet T ∧ ∀ U : Finset α, LinearSet U →
      (∑ x ∈ U, f x) + (L-1) * (∑ x ∈ U \ F, f x) ≤ ∑ x ∈ T, f x := by
  let G := F.powerset.filter LinearSet
  have he : (∅ : Finset α) ∈ G := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),fun _ _ hx _ => (Finset.notMem_empty _ hx).elim⟩
  obtain ⟨T,hT,ht⟩ := G.exists_max_image (fun U => ∑ x ∈ U, f x) ⟨∅,he⟩
  obtain ⟨hs,hc⟩ := Finset.mem_filter.mp hT
  refine ⟨T,Finset.mem_powerset.mp hs,hc,?_⟩
  intro U hU
  obtain ⟨V,hV,hv,hb⟩ := h U hU
  exact hb.trans (ht V (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hV,hv⟩))

theorem Captures.optimal_support (h : Captures F L f) (hL : 1 < L) (hf : ∀ x, 0 ≤ f x)
    (hu : LinearSet U) (hm : ∀ T : Finset α, LinearSet T → (∑ x ∈ T, f x) ≤ ∑ x ∈ U, f x) :
    positiveCore f U ⊆ F := by
  intro x hx
  obtain ⟨hU,hp⟩ := Finset.mem_filter.mp hx
  by_contra hnot
  have hs : 0 < ∑ y ∈ U \ F, f y :=
    Finset.sum_pos' (fun _ _ => hf _) ⟨x,Finset.mem_sdiff.mpr ⟨hU,hnot⟩,hp⟩
  obtain ⟨T,_,hc,hb⟩ := h U hu
  exact (lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hL) hs)).not_ge (hb.trans (hm T hc))

end ChainOptima
