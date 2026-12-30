module

public import FourReverse.Silence

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

variable {G Y X : Type*} [AddCommGroup G] [AddCommGroup Y]
  {L : I → Y →+ G} {s : Y → Angle}

open Equiv

namespace Model

variable (R : Model L s X)

def shift (h : full L) (i : I) (a : G) : Perm R.Core :=
  (R.V i a).subtypePerm (R.core_stable h i a)

lemma local_defect (h : full L) (i : I) (x y : G) :
    R.localDefect h i x y =
      defect (R.shift h i x) (R.shift h i y) (R.shift h i (x+y)) := by
  apply Perm.ext
  intro z
  exact Subtype.ext rfl

lemma central_at_site (h : full L) (i : I) (a b t : G) :
    Commute (R.localDefect h i a b) (R.shift h i t) := by
  have hc := R.at_multiplier i a b
  have hv := R.at_site i t
  have hs : R.At i (bracket (R.multiplier i a b) (R.V i t)) :=
    ((hc.mul hv).mul hc.inv).mul hv.inv
  apply bracket_eq_one.mp
  apply Perm.ext
  intro z
  exact Subtype.ext (z.2 i _ hs (R.single_bracket h i a b t))

lemma factors_commute (h : full L) (i j : I) (a b c d : G) :
    Commute (R.localDefect h i a b) (R.localDefect h j c d) := by
  by_cases he : i = j
  · subst j
    rw [R.local_defect h i c d]
    have hc := R.central_at_site h i a b
    exact ((hc c).mul_right (hc d)).mul_right (hc _).inv_right
  apply Perm.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun (R.multiplier_apart he a b c d).eq z.val)

lemma factor_cancel (h : full L) (i : I) (x y : G) :
    R.localDefect h i x y * R.shift h i (x+y) = R.shift h i x * R.shift h i y := by
  rw [R.local_defect, defect, inv_mul_cancel_right]

lemma cocycle (h : full L) (i : I) (x y z : G) :
    R.localDefect h i x y * R.localDefect h i (x+y) z =
      R.localDefect h i y z * R.localDefect h i x (y+z) := by
  apply mul_right_cancel (b := R.shift h i (x+y+z))
  rw [mul_assoc, R.factor_cancel, ← mul_assoc, R.factor_cancel, add_assoc x,
    mul_assoc (R.localDefect h i y z), R.factor_cancel,
    ← mul_assoc (R.localDefect h i y z), (R.central_at_site h i y z x).eq,
    mul_assoc _ (R.localDefect h i y z), R.factor_cancel, mul_assoc]

lemma defects_scalar (h : full L) (i : I) (a b : G) (t : Angle) :
    Commute (R.localDefect h i a b) (R.phase t) := by
  apply Perm.ext
  intro z
  exact Subtype.ext (DFunLike.congr_fun ((R.at_multiplier i a b).1 t).eq z.val)

def generators (h : full L) : Set (Perm R.Core) :=
  {g | (∃ a, g = R.phase a) ∨ (∃ i x y, g = R.localDefect h i x y)}

lemma commute_generators (h : full L) : (R.generators h).Pairwise Commute := by
  rintro _ (⟨a,rfl⟩|⟨i,x,y,rfl⟩) _ (⟨b,rfl⟩|⟨j,z,w,rfl⟩) _
  · unfold Commute SemiconjBy
    rw [← R.phase_add, add_comm, R.phase_add]
  · exact (R.defects_scalar h _ _ _ _).symm
  · exact R.defects_scalar h _ _ _ _
  · exact R.factors_commute h _ _ _ _ _ _

end Model

end FourReverse
