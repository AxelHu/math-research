module

public import FourReverse.Character

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

namespace Model

variable (R : Model L s X)

abbrev Scalars (h : full L) := Additive (Subgroup.closure (R.generators h))

instance commute_closure (h : full L) :
    IsMulCommutative (Subgroup.closure (R.generators h)) :=
  Subgroup.isMulCommutative_closure (R.commute_generators h)

local instance comm (h : full L) : CommGroup (Subgroup.closure (R.generators h)) where
  mul_comm a b := Subtype.ext (setLike_mul_comm a.2 b.2)

def onCore (h : full L) (a : R.Scalars h) : Perm R.Core := a.toMul.val

def scalarCopy (h : full L) : Angle →+ R.Scalars h :=
  AddMonoidHom.mk'
    (fun t => Additive.ofMul (⟨R.phase t,
      Subgroup.subset_closure (show R.phase t ∈ R.generators h from .inl ⟨t,rfl⟩)⟩ :
        Subgroup.closure (R.generators h)))
    (by
      intro x y
      apply Additive.toMul.injective
      exact Subtype.ext (R.phase_add x y))

def coc (h : full L) (i : I) (x y : G) : R.Scalars h :=
  Additive.ofMul ⟨R.localDefect h i x y,
    Subgroup.subset_closure (show R.localDefect h i x y ∈ R.generators h from
      .inr ⟨i,x,y,rfl⟩)⟩

lemma coc_cycle (h : full L) (i : I) (x y z : G) :
    R.coc h i x y + R.coc h i (x+y) z =
      R.coc h i y z + R.coc h i x (y+z) := by
  apply Additive.toMul.injective
  exact Subtype.ext (R.cocycle h i x y z)

lemma coc_zero (h : full L) (i : I) (x : G) : R.coc h i 0 x = 0 := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply Perm.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun (R.factor_zero_left i x) z.val)

def anchor : R.Core := ⟨R.state,R.core_state⟩

lemma phase_faithful (h : full L) :
    Function.Injective (fun t => R.onCore h (R.scalarCopy h t) R.anchor) :=
  fun _ _ he => R.faithful (congrArg Subtype.val he)

lemma coc_joint (h : full L) (z w : Y) :
    R.onCore h (∑ i, R.coc h i (L i z) (L i w)) R.anchor =
    R.onCore h (R.scalarCopy h (delta s z w)) R.anchor := by
  rw [Fin.sum_univ_four]
  exact Subtype.ext (R.eval_factors z w)

/-- Two questions give identical commutator data on the chosen state. -/
def linked (i : I) (x x' : G) : Prop :=
  ∀ y, bracket (R.V i y) (R.V i x) R.state =
    bracket (R.V i y) (R.V i x') R.state

lemma action_ratio (h : full L) (i : I) (x y : G) :
    (R.onCore h (R.coc h i x y - R.coc h i y x) R.anchor).val =
      bracket (R.V i x) (R.V i y) R.state := by
  change (R.multiplier i x y * (R.multiplier i y x)⁻¹) R.state = _
  congr 1
  unfold multiplier defect bracket
  rw [add_comm y x]
  group

include R in
theorem project_with_links (h : full L) :
    ∃ m : I → G → G → Angle,
      (∀ i x, m i 0 x = 0) ∧
      (∀ i x y z, m i x y + m i (x+y) z = m i y z + m i x (y+z)) ∧
      (∀ z w, (∑ i, m i (L i z) (L i w)) = delta s z w) ∧
      ∀ i x x', R.linked i x x' → ∀ y,
        m i y x - m i x y = m i y x' - m i x' y := by
  obtain ⟨χ,e⟩ := extend_phase R.anchor (R.onCore h) rfl (fun _ _ => rfl)
    (R.scalarCopy h) (R.phase_faithful h)
  refine ⟨fun i x y => χ (R.coc h i x y),?_,?_,?_,?_⟩
  · intro i x
    exact (congrArg χ (R.coc_zero h i x)).trans (map_zero χ)
  · intro i x y z
    rw [← map_add, ← map_add, R.coc_cycle]
  · intro z w
    rw [← map_sum]
    exact e _ _ (R.coc_joint h z w)
  intro i x u hlink y
  have respect (a b : R.Scalars h)
      (he : R.onCore h a R.anchor = R.onCore h b R.anchor) : χ a = χ b := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply e
    rw [map_zero, sub_eq_neg_add]
    change (R.onCore h b)⁻¹ (R.onCore h a R.anchor) = R.anchor
    rw [he, ← Perm.mul_apply, inv_mul_cancel]
    rfl
  rw [← map_sub, ← map_sub]
  apply respect
  apply Subtype.ext
  rw [R.action_ratio h, R.action_ratio h]
  exact hlink y

include R in
theorem project (h : full L) :
    ∃ m : I → G → G → Angle,
      (∀ i x, m i 0 x = 0) ∧
      (∀ i x y z, m i x y + m i (x+y) z = m i y z + m i x (y+z)) ∧
      ∀ z w, (∑ i, m i (L i z) (L i w)) = delta s z w := by
  obtain ⟨m, hz, hc, hd, _⟩ := R.project_with_links h
  exact ⟨m, hz, hc, hd⟩

end Model

end FourReverse
