import ExposureLength.PairDrift

/-! A product admits an explicit bad two-term maximum from drift,
and an explicit bad three-term maximum from escape and drift. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem drift_two (hk : ConeHyp K) (hl : ConeHyp L)
    (hne : ∃ x ∈ K, x ≠ 0) (hd : drift L) (hm : 2 ≤ m) :
    ¬DominationFor (K ×ˢ L) (Fin m) := by
  obtain ⟨v,hv,w,hz,huw⟩ := hd
  obtain ⟨_,u,_,_,hu⟩ := hk.separating_family
  obtain ⟨x,hx,h0⟩ := hne
  have hp : 0 < u x := (norm_pos_iff.mpr h0).trans_le (hu x hx)
  have hf : first V u ∈ DualFace (K ×ˢ L) (two u v w) := by
    intro p h
    refine ⟨(norm_nonneg _).trans (hu _ h.1),fun he => ?_⟩
    change u p.1 = 0
    rw [two_zero hu hv hz h he.le,map_zero]
  have hr : ∀ p ∈ K ×ˢ L, 0 ≤ two u v w p :=
    fun _ h => (hv _ h.2).trans (le_max_left _ _)
  have hb : UnboundedRatio (K ×ˢ L) (two u v w) (first V u) := by
    intro c hc
    obtain ⟨y,hy,he,hpos,hlt⟩ := scale_ratio hl hv hz huw hp
      (div_pos hp (show 0 < c+1 by linarith))
    refine ⟨(x,y),⟨hx,hy⟩,?_⟩
    change c * max (v y) (u x - w y) < u x
    rw [he,sub_self,max_eq_left hpos.le]
    rw [lt_div_iff₀ (by linarith : 0 < c+1)] at hlt
    nlinarith only [hpos,hlt]
  exact hb.not_domination (two_max _ _ _ _ _) hr hf (by simpa using hm)

variable {w : V →ₗ[ℝ] ℝ} {a b : E →ₗ[ℝ] ℝ}

def three (a u : E →ₗ[ℝ] ℝ) (v w : V →ₗ[ℝ] ℝ) (p : E × V) :=
  max (a p.1) (two u v w p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem three_face (hu : ∀ x ∈ K, ‖x‖ ≤ u x) (hv : v ∈ DualPos L)
    (hz : ∀ y ∈ L, v y = 0 → w y ≤ 0) (hb : b ∈ DualPos K) :
    first V b ∈ DualFace (K ×ˢ L) (three a u v w) := by
  intro p hp
  refine ⟨hb _ hp.1,fun he => ?_⟩
  have ht : two u v w p ≤ 0 := (le_max_right _ _).trans_eq he
  change b p.1 = 0
  rw [two_zero hu hv hz hp ht,map_zero]

theorem three_contact (hl : ConeHyp L) (hu : ∀ x ∈ K, ‖x‖ ≤ u x)
    (hv : v ∈ DualPos L) (hz : ∀ y ∈ L, v y = 0 → w y ≤ 0)
    (hd : UnboundedRatio L v w) (ha : nearby K a (DualPos K)) :
    ContactLimit (K ×ˢ L) (three a u v w) (first V a) := by
  intro ε hε
  obtain ⟨b,hb,hn,x,hx,hb0,hax⟩ := ha ε hε
  have hx0 : x ≠ 0 := fun he => hax.ne' (he ▸ map_zero a)
  have hp := (norm_pos_iff.mpr hx0).trans_le (hu x hx)
  obtain ⟨y,hy,he,hpos,hlt⟩ := scale_ratio hl hv hz hd hp hax
  have hval : three a u v w (x,y) = a x := by
    change max (a x) (max (v y) (u x - w y)) = a x
    rw [he,sub_self,max_eq_left hpos.le,max_eq_left hlt.le]
  exact ⟨first V b,three_face hu hv hz hb,(first_norm V b a).trans_lt hn,
    (x,y),⟨hx,hy⟩,hax.trans_eq hval.symm,hb0,hval.symm⟩

theorem escape_three (hk : ConeHyp K) (hl : ConeHyp L)
    (he : escape K) (hd : drift L) (hm : 3 ≤ m) :
    ¬StableFor (K ×ˢ L) (Fin m) := by
  obtain ⟨a,ha,hlim⟩ := he
  obtain ⟨v,hv,w,hz,huw⟩ := hd
  obtain ⟨_,u,_,_,hu⟩ := hk.separating_family
  have hp := three_contact hl hu hv hz huw hlim
  have hs : ¬Stable (K ×ˢ L) (three a u v w) :=
    hp.lower (three_face hu hv hz ha) (fun _ _ => ⟨le_max_left _ _,le_rfl⟩)
      (Set.Subset.refl _)
  intro hs'
  have hcard : Fintype.card (Option (Option Unit)) ≤ Fintype.card (Fin m) := by
    simpa using hm
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hmax := adjoin_max (two_max K L u v w) (first V a)
  exact hs (hs' _ _ (maximum_surjection hmax (Function.invFun_surjective e.injective))
    (fun _ hp => (ha _ hp.1).trans (le_max_left _ _)))

end TangentChains.Pair
