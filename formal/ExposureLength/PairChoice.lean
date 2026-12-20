import ExposureLength.PairSlice

/-! A positive contact of the first form at which the second
form is nonpositive projects to a contact of the same type on
at least one factor. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}

variable {f : E × V →ₗ[ℝ] ℝ}

theorem choose_side (hk : ConeHyp K) (hl : ConeHyp L) (hg : g ∈ DualPos (K ×ˢ L))
    (hf : f ∈ DualPos (cut (K ×ˢ L) g)) (hx : x ∈ K) (hy : y ∈ L)
    (hp : 0 < g (x,y)) (hn : f (x,y) ≤ 0) :
    (0 < left g x ∧ left f x ≤ 0) ∨ (0 < right g y ∧ right f y ≤ 0) := by
  rw [split_eval] at hp hn
  rcases (left_pos hl hg x hx).eq_or_lt with he|he
  · have h0 : 0 ≤ left f x := hf (x,0) ⟨⟨hx,hl.zero⟩,he.symm⟩
    exact Or.inr ⟨by linarith only [he,hp],by linarith only [h0,hn]⟩
  rcases (right_pos hk hg y hy).eq_or_lt with he'|he'
  · have h0 : 0 ≤ right f y := hf (0,y) ⟨⟨hk.zero,hy⟩,he'.symm⟩
    exact Or.inl ⟨he,by linarith only [h0,hn]⟩
  rcases le_or_gt (left f x) 0 with hv|hv
  · exact Or.inl ⟨he,hv⟩
  exact Or.inr ⟨he',by linarith only [hv,hn]⟩

theorem left_part (hl : ConeHyp L)
    (hq : q ∈ normals (K ×ˢ L) (part (K ×ˢ L) g f)) :
    left q ∈ normals K (part K (left g) (left f)) :=
  ⟨left_pos hl hq.1,fun x hx => hq.2 (x,0) ⟨⟨⟨hx.1.1,hl.zero⟩,hx.1.2⟩,hx.2⟩⟩

theorem right_part (hk : ConeHyp K)
    (hq : q ∈ normals (K ×ˢ L) (part (K ×ˢ L) g f)) :
    right q ∈ normals L (part L (right g) (right f)) :=
  ⟨right_pos hk hq.1,fun y hy => hq.2 (0,y) ⟨⟨⟨hk.zero,hy.1.1⟩,hy.1.2⟩,hy.2⟩⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

theorem choose_limit (hk : ConeHyp K) (hl : ConeHyp L)
    (hg : g ∈ DualPos (K ×ˢ L)) (hf : f ∈ DualPos (cut (K ×ˢ L) g))
    {X : Set (E × V)} (hx : X ⊆ K ×ˢ L) (hn : ∀ z ∈ X, f z ≤ 0)
    (hp : nearby X g (normals (K ×ˢ L) (part (K ×ˢ L) g f))) :
    nearby (keep K (left f)) (left g) (normals K (part K (left g) (left f))) ∨
    nearby (keep L (right f)) (right g) (normals L (part L (right g) (right f))) := by
  by_contra! hbad
  obtain ⟨h1,h2⟩ := hbad
  unfold nearby at h1 h2
  push Not at h1 h2
  obtain ⟨a,ha,ha'⟩ := h1
  obtain ⟨b,hb,hb'⟩ := h2
  obtain ⟨q,hq,hsmall,⟨x,y⟩,hz,hzero,hpos⟩ := hp (min a b) (lt_min ha hb)
  have hxy := hx hz
  obtain ⟨he,he'⟩ := dual_split hk hl hq.1 hxy.1 hxy.2 hzero
  rcases choose_side hk hl hg hf hxy.1 hxy.2 hpos (hn _ hz) with ht|ht
  · have hs := (left_norm q g).trans_lt (hsmall.trans_le (min_le_left _ _))
    exact ht.1.not_ge (ha' _ (left_part hl hq) hs x ⟨hxy.1,ht.2⟩ he)
  have hs := (right_norm q g).trans_lt (hsmall.trans_le (min_le_right _ _))
  exact ht.1.not_ge (hb' _ (right_part hk hq) hs y ⟨hxy.2,ht.2⟩ he')

end TangentChains.Pair
