import ExposureLength.PairNorm

/-! Failure on a factor lifts without increasing length. For one
term, domination also descends to the two separate estimates. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}

theorem domination_factors (hk : ConeHyp K) (hl : ConeHyp L)
    (hd : DominationFor (K ×ˢ L) ι) : DominationFor K ι ∧ DominationFor L ι := by
  constructor
  · intro F R hm hr g hg
    obtain ⟨c,hc,hb⟩ := hd (fun i => first V (F i)) (fun z => R z.1)
      (fun _ hz => hm _ hz.1) (fun _ hz => hr _ hz.1) (first V g) (fun _ hz => hg _ hz.1)
    exact ⟨c,hc,fun x hx => hb (x,0) ⟨hx,hl.zero⟩⟩
  intro F R hm hr g hg
  obtain ⟨c,hc,hb⟩ := hd (fun i => second E (F i)) (fun z => R z.2)
    (fun _ hz => hm _ hz.2) (fun _ hz => hr _ hz.2) (second E g) (fun _ hz => hg _ hz.2)
  exact ⟨c,hc,fun y hy => hb (0,y) ⟨hk.zero,hy⟩⟩

theorem domination_one (hk : ConeHyp K) (hl : ConeHyp L) :
    DominationFor (K ×ˢ L) (Fin 1) ↔ DominationFor K (Fin 1) ∧ DominationFor L (Fin 1) := by
  refine ⟨domination_factors hk hl,?_⟩
  rintro ⟨hL,hR⟩ F T hm hr h hh
  obtain ⟨a,ha,ha'⟩ := hL _ _ (left_maximum hl hm) (fun x hx => hr (x,0) ⟨hx,hl.zero⟩)
    _ (left_face hl hh)
  obtain ⟨b,hb,hb'⟩ := hR _ _ (right_maximum hk hm) (fun y hy => hr (0,y) ⟨hk.zero,hy⟩)
    _ (right_face hk hh)
  have he (z) (hz : z ∈ K ×ˢ L) : T z = F 0 z := by
    obtain ⟨i,hi⟩ := (hm z hz).2
    rw [Fin.eq_zero i] at hi
    exact hi.symm
  refine ⟨max a b,ha.trans (le_max_left a b),?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  have hz : T (x,y) = T (x,0) + T (0,y) := by
    rw [he (x,y) ⟨hx,hy⟩,he (x,0) ⟨hx,hl.zero⟩,he (0,y) ⟨hk.zero,hy⟩]
    exact split_eval (F 0) x y
  rw [split_eval,hz,mul_add]
  exact add_le_add
    ((ha' _ hx).trans (mul_le_mul_of_nonneg_right (le_max_left a b) (hr _ ⟨hx,hl.zero⟩)))
    ((hb' _ hy).trans (mul_le_mul_of_nonneg_right (le_max_right a b) (hr _ ⟨hk.zero,hy⟩)))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem stable_factors [Fintype ι] (hk : ConeHyp K) (hl : ConeHyp L)
    (hs : StableFor (K ×ˢ L) ι) : StableFor K ι ∧ StableFor L ι := by
  constructor
  · intro F R hm hr
    by_contra hn
    obtain ⟨a,ha,hg,hu⟩ := supporting_limit hk hm hr hn
    let g := average F a
    let T (z : E × V) := R z.1
    have hface : first V g ∈ DualFace (K ×ˢ L) T := fun _ hz => hg _ hz.1
    have hc : ContactLimit (K ×ˢ L) T (first V g) := by
      intro ε hε
      obtain ⟨q,hq,hsmall,x,hx,hpos,h0,he⟩ := hu ε hε
      exact ⟨first V q,fun _ hz => hq _ hz.1,(first_norm V q g).trans_lt hsmall,
        (x,0),⟨hx,hl.zero⟩,hpos,h0,he⟩
    have hf := hc.lower hface (T := T)
      (fun _ hz => ⟨average_le ha hm hz.1,le_rfl⟩) (Set.Subset.refl _)
    exact hf (hs (fun i => first V (F i)) T (fun _ hz => hm _ hz.1) (fun _ hz => hr _ hz.1))
  intro F R hm hr
  by_contra hn
  obtain ⟨a,ha,hg,hu⟩ := supporting_limit hl hm hr hn
  let g := average F a
  let T (z : E × V) := R z.2
  have hface : second E g ∈ DualFace (K ×ˢ L) T := fun _ hz => hg _ hz.2
  have hc : ContactLimit (K ×ˢ L) T (second E g) := by
    intro ε hε
    obtain ⟨q,hq,hsmall,y,hy,hpos,h0,he⟩ := hu ε hε
    exact ⟨second E q,fun _ hz => hq _ hz.2,(second_norm E q g).trans_lt hsmall,
      (0,y),⟨hk.zero,hy⟩,hpos,h0,he⟩
  have hf := hc.lower hface (T := T)
    (fun _ hz => ⟨average_le ha hm hz.2,le_rfl⟩) (Set.Subset.refl _)
  exact hf (hs (fun i => second E (F i)) T (fun _ hz => hm _ hz.2) (fun _ hz => hr _ hz.2))

end TangentChains.Pair
