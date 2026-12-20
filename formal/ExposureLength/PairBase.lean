import ExposureLength.FixedPair

/-! Product cones and restriction of forms, maxima and normals
to their coordinate axes. -/

noncomputable section
namespace TangentChains.Pair

open Reduction Sections Length Difference
open scoped Classical

variable {E V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {K : Set E} {L : Set V} {m : ℕ}
    {g q : E × V →ₗ[ℝ] ℝ} {u : E →ₗ[ℝ] ℝ} {v : V →ₗ[ℝ] ℝ}
    {x : E} {y : V} {R : E × V → ℝ} {F : ι → E × V →ₗ[ℝ] ℝ}

theorem cone (hk : ConeHyp K) (hl : ConeHyp L) : ConeHyp (K ×ˢ L) := by
  refine ⟨⟨hk.zero,hl.zero⟩,?_,?_,hk.closed.prod hl.closed,?_⟩
  · exact fun _ _ ha hb => ⟨hk.add ha.1 hb.1,hl.add ha.2 hb.2⟩
  · exact fun _ _ ht ha => ⟨hk.scale ht ha.1,hl.scale ht ha.2⟩
  exact fun _ ha hb => Prod.ext (hk.pointed ha.1 hb.1) (hl.pointed ha.2 hb.2)

def left (g : E × V →ₗ[ℝ] ℝ) := g.comp (LinearMap.inl ℝ E V)

def right (g : E × V →ₗ[ℝ] ℝ) := g.comp (LinearMap.inr ℝ E V)

def first (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : E →ₗ[ℝ] ℝ) := u.comp (LinearMap.fst ℝ E V)

def second (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : V →ₗ[ℝ] ℝ) := v.comp (LinearMap.snd ℝ E V)

theorem split_eval (g : E × V →ₗ[ℝ] ℝ) (x : E) (y : V) :
    g (x,y) = left g x + right g y := by
  change g (x,y) = g (x,0) + g (0,y)
  rw [← map_add,Prod.mk_add_mk,add_zero,zero_add]

theorem left_pos (hl : ConeHyp L) (hg : g ∈ DualPos (K ×ˢ L)) : left g ∈ DualPos K :=
  fun x hx => hg (x,0) ⟨hx,hl.zero⟩

theorem right_pos (hk : ConeHyp K) (hg : g ∈ DualPos (K ×ˢ L)) : right g ∈ DualPos L :=
  fun y hy => hg (0,y) ⟨hk.zero,hy⟩

theorem dual_split (hk : ConeHyp K) (hl : ConeHyp L) (hg : g ∈ DualPos (K ×ˢ L))
    (hx : x ∈ K) (hy : y ∈ L) (hz : g (x,y) = 0) : left g x = 0 ∧ right g y = 0 := by
  rw [split_eval] at hz
  have ha := left_pos hl hg x hx
  have hb := right_pos hk hg y hy
  exact ⟨by linarith only [ha,hb,hz],by linarith only [ha,hb,hz]⟩

theorem left_face (hl : ConeHyp L) (hg : g ∈ DualFace (K ×ˢ L) R) :
    left g ∈ DualFace K (fun x => R (x,0)) :=
  fun x hx => hg (x,0) ⟨hx,hl.zero⟩

theorem right_face (hk : ConeHyp K) (hg : g ∈ DualFace (K ×ˢ L) R) :
    right g ∈ DualFace L (fun y => R (0,y)) :=
  fun y hy => hg (0,y) ⟨hk.zero,hy⟩

theorem left_maximum (hl : ConeHyp L) (hm : MaximumOn (K ×ˢ L) F R) :
    MaximumOn K (fun i => left (F i)) (fun x => R (x,0)) :=
  fun x hx => hm (x,0) ⟨hx,hl.zero⟩

theorem right_maximum (hk : ConeHyp K) (hm : MaximumOn (K ×ˢ L) F R) :
    MaximumOn L (fun i => right (F i)) (fun y => R (0,y)) :=
  fun y hy => hm (0,y) ⟨hk.zero,hy⟩

end TangentChains.Pair
