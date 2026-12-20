import ExposureLength.PairProject

/-! Correcting the exposed form on the second axis gives a
simultaneous admissible cut in the projected recursion. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}


variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {X A : Set (E × V)} {B : Set E} {a : E →ₗ[ℝ] ℝ} {b : V →ₗ[ℝ] ℝ}

theorem Track.advance (ht : Track L X g A B a b) (hx : X ⊆ K ×ˢ L)
    (hd : ¬drift L) :
    ∃ a' b', Track L X g (step X A) (step (shadow K X g) B) a' b' := by
  obtain ⟨f,hf,he⟩ := exposing_step X A
  obtain ⟨c,hc,hcorr⟩ := correct (b := right f) hd ht.pos
    (fun y hy hb => hf.1 _ (ht.snd y hy hb))
  let a' := c • a + left f
  let b' := c • b + right f
  have hp : b' ∈ DualPos L := fun y hy => (ht.pos y hy).trans (hcorr y hy)
  have hneg (z) (hz : z ∈ X) (hz' : right g z.2 = 0) : a' z.1 + b' z.2 ≤ 0 := by
    have hm := mul_nonpos_of_nonneg_of_nonpos hc (ht.small z hz hz')
    have hh := hf.2 z hz
    have hf' : f z = left f z.1 + right f z.2 := split_eval f _ _
    simp only [a',b',LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    linarith only [hm,hh,hf']
  have hleft (x) (h : x ∈ B) : a' x = f (x,0) := by
    change (c • a + left f) x = left f x
    rw [LinearMap.add_apply,LinearMap.smul_apply,ht.zero _ h,smul_zero,zero_add]
  have ha : a' ∈ DualPos B := fun x h => (hf.1 _ (ht.fst x h)).trans_eq (hleft x h).symm
  have hz (x) (h : x ∈ step (shadow K X g) B) : a' x = 0 :=
    h.2 _ (allowed_left hx hp hneg ha)
  rw [he]
  refine ⟨a',b',hp,hneg,hz,?_,?_⟩
  · exact fun x h => ⟨ht.fst _ h.1,(hleft x h.1).symm.trans (hz x h)⟩
  intro y hy hy'
  have hb : b y = 0 := le_antisymm ((hcorr _ hy).trans_eq hy') (ht.pos y hy)
  refine ⟨ht.snd y hy hb,?_⟩
  change right f y = 0
  simpa only [b',LinearMap.add_apply,LinearMap.smul_apply,hb,smul_zero,zero_add] using hy'

theorem Track.descend_fst (ht : Track L X g A B a b) (hx : X ⊆ K ×ˢ L)
    (hd : ¬drift L) (m : ℕ) :
    ∀ x ∈ descend (shadow K X g) m B, (x,0) ∈ descend X m A := by
  induction m generalizing A B a b with
  | zero => exact ht.fst
  | succ m ih =>
    obtain ⟨a',b',ht'⟩ := ht.advance hx hd
    exact ih ht'

end TangentChains.Pair
