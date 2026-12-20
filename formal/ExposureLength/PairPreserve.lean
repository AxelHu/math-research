import ExposureLength.PairDescent

/-! If a factor admits neither of the two bad configurations,
projection to the other factor preserves every stability failure. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem no_escape (hn : ¬escape K) (hg : u ∈ DualPos K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ DualPos K, ‖LinearMap.toContinuousLinearMap (q-u)‖ < δ →
      ∀ x ∈ K, q x = 0 → u x = 0 := by
  have he : ¬nearby K u (DualPos K) := fun h => hn ⟨u,hg,h⟩
  unfold nearby at he
  push Not at he
  obtain ⟨δ,hδ,hh⟩ := he
  exact ⟨δ,hδ,fun q hq hq' x hx he => le_antisymm (hh q hq hq' x hx he) (hg x hx)⟩

theorem project_contact (hk : ConeHyp K) (hl : ConeHyp L)
    (hd : ¬drift L) (hn : ¬escape L) (ht : ContactTest (K ×ˢ L) m) :
    ContactTest K m := by
  obtain ⟨g,hg,X,hx,hr,_,hh⟩ := ht
  let Y := shadow K X g
  have hY : Region Y := subcone_region hk _
  have hy : Y ⊆ K := fun _ hy => hy.1
  have hm (x) (h : x ∈ terminal K Y (left g) m) :
      (x,0) ∈ terminal (K ×ˢ L) X g m := by
    rw [terminal,← descend_eq hY (cut_region (of_hyp hk) (left g))] at h
    rw [terminal,← descend_eq hr (cut_region (of_hyp (cone hk hl)) g)]
    exact (start_track hk hl X hg).descend_fst hx hd m x h
  refine ⟨left g,left_pos hl hg,Y,hy,hY,subcone_closed hk _,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hbound⟩ := no_escape hn (right_pos hk hg)
  obtain ⟨q,hq,hsmall,⟨x,y⟩,hz,h0,hpos⟩ := hh (min ε δ) (lt_min hε hδ)
  have hxy := hx hz
  obtain ⟨hqx,hqy⟩ := dual_split hk hl hq.1 hxy.1 hxy.2 h0
  have hgy := hbound _ (right_pos hk hq.1)
    ((right_norm q g).trans_lt (hsmall.trans_le (min_le_right _ _))) y hxy.2 hqy
  have hxin : x ∈ Y := ⟨hxy.1,fun a => a.property (x,y) hz hgy⟩
  rw [split_eval,hgy,add_zero] at hpos
  exact ⟨left q,⟨left_pos hl hq.1,fun x h => hq.2 _ (hm x h)⟩,
    (left_norm q g).trans_lt (hsmall.trans_le (min_le_left _ _)),x,hxin,hqx,hpos⟩

theorem stable_project (hk : ConeHyp K) (hl : ConeHyp L)
    (hd : ¬drift L) (hn : ¬escape L) :
    StableFor (K ×ˢ L) (Fin (m+1)) ↔ StableFor K (Fin (m+1)) := by
  refine ⟨fun h => (stable_factors hk hl h).1,?_⟩
  intro hs
  by_contra hb
  exact (project_contact hk hl hd hn ((contact_iff (cone hk hl)).mp hb)).failure hk hs

end TangentChains.Pair
