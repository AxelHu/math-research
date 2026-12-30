module

public import FourReverse.Tensor

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

open Equiv

section

variable {S : Type*} [Group S]

lemma bracket_defect (a b c : S) :
    bracket a b = FourReverse.defect a b c * (FourReverse.defect b a c)⁻¹ := by
  unfold bracket FourReverse.defect
  group

lemma bracket_product (a b : S) : a * b = bracket a b * b * a := by
  unfold bracket
  group

end

namespace Model

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle} (R : Model L s X)

/-- The local commutator computed in the cyclic space. -/
def commutator (h : full L) (i : I) (a b : G) : Perm R.Core :=
  R.localDefect h i a b * (R.localDefect h i b a)⁻¹

lemma commutator_apply (h : full L) (i : I) (a b : G) (u : R.Core) :
    (R.commutator h i a b u).val = bracket (R.V i a) (R.V i b) u.val := by
  change (R.multiplier i a b * (R.multiplier i b a)⁻¹) u.val = _
  unfold multiplier
  rw [add_comm b a, ← bracket_defect]

lemma commutes (h : full L) (i j : I) (a b t : G) :
    Commute (R.commutator h i a b) (R.shift h j t) := by
  by_cases hij : i = j
  · subst j
    exact (R.central_at_site h i a b t).mul_left (R.central_at_site h i b a t).inv_left
  apply Perm.ext
  intro u
  apply Subtype.ext
  rw [Perm.mul_apply, Perm.mul_apply, R.commutator_apply]
  change bracket (R.V i a) (R.V i b) (R.V j t u.val) =
    R.V j t (R.commutator h i a b u).val
  rw [R.commutator_apply]
  have h₁ := R.sites hij a t
  have h₂ := R.sites hij b t
  exact move (((h₁.mul_left h₂).mul_left h₁.inv_left).mul_left h₂.inv_left) u.val

lemma moves_at_row (h : full L) (i : I) (a b : G) (z : Y) :
    bracket (R.V i a) (R.V i b) (joint (R.row z) R.state) =
      joint (R.row z) (bracket (R.V i a) (R.V i b) R.state) := by
  have hc := joint_commute (fun j => R.commutes h i j a b (L j z))
  have he := congrArg Subtype.val (move hc R.anchor)
  rw [R.commutator_apply] at he
  change _ = joint (R.row z) (R.commutator h i a b R.anchor).val at he
  rw [R.commutator_apply] at he
  exact he

lemma commute_on_state (h : full L) (i : I) (a b c d : G) :
    bracket (R.V i a) (R.V i b) (bracket (R.V i c) (R.V i d) R.state) =
      bracket (R.V i c) (R.V i d) (bracket (R.V i a) (R.V i b) R.state) := by
  have hc (x y) : Commute (R.commutator h i a b) (R.localDefect h i x y) :=
    (R.factors_commute h i i a b x y).mul_left (R.factors_commute h i i b a x y).inv_left
  have he := congrArg Subtype.val (move ((hc c d).mul_right (hc d c).inv_right) R.anchor)
  change (R.commutator h i a b (R.commutator h i c d R.anchor)).val =
    (R.commutator h i c d (R.commutator h i a b R.anchor)).val at he
  simp only [R.commutator_apply] at he
  exact he

lemma row_local_bracket (z : Y) (i : I) (x : G) :
    bracket (joint (R.row z)) (R.V i x) =
      bracket (R.V i (L i z)) (R.V i x) := by
  let f (j : I) := if j = i then R.V i x else 1
  have hsingle : joint f = R.V i x := by
    rw [joint_single i (by intro j hj; simp [f, hj])]
    simp [f]
  have hff : Apart f f := by
    intro j k h
    by_cases hj : j = i
    · subst j
      simp [f, Ne.symm h]
    simp [f, hj]
  have hrow : Apart (R.row z) f := by
    intro j k h
    by_cases hk : k = i
    · subst k
      simpa [f, row] using R.sites h (L j z) x
    simp [f, hk]
  conv => lhs; rw [← hsingle, bracket_joint (R.row_apart _ _) hff hrow]
  rw [joint_single i (by intro j hj; simp [f, hj, bracket])]
  simp [f, row]

lemma row_action (h : full L) (z : Y) (i : I) (x : G) :
    joint (R.row z) (R.V i x R.state) =
      R.V i x (R.scalar (s z) (bracket (R.V i (L i z)) (R.V i x) R.state)) := by
  have hc := R.commutes h i i (L i z) x x
  have he := congrArg Subtype.val (move hc R.anchor)
  rw [R.commutator_apply] at he
  change _ = R.V i x (R.commutator h i (L i z) x R.anchor).val at he
  rw [R.commutator_apply] at he
  have ht := R.at_site i (L i z)
  have hx := R.at_site i x
  have hb : Commute (bracket (R.V i (L i z)) (R.V i x)) (R.scalar (s z)) :=
    (((ht.mul hx).mul ht.inv).mul hx.inv).1 (s z)
  rw [← Perm.mul_apply, bracket_product, R.row_local_bracket, Perm.mul_apply, R.eval_row,
    Perm.mul_apply, move (R.central _ _ _).symm, move hb]
  rw [move (R.central _ _ _).symm]
  exact congrArg (R.scalar (s z)) he

end Model

end FourReverse
