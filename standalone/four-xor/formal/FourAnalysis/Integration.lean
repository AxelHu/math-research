module

public import FourAnalysis.Centre
public import FourAnalysis.Angle
public import FourGame.Quadratic

@[expose] public section

/-!
# Integrating a symmetric family of characters

We reuse the central-extension lemma for symmetric circle-valued
pairings. In particular no choice of halves in the input group is required.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X]

def value (ξ : AddChar X ℂ) (x : X) : UnitAddCircle :=
  FourCircle.angle ⟨ξ x, mem_sphere_zero_iff_norm.2 (ξ.norm_apply x)⟩

lemma phase_value (ξ : AddChar X ℂ) (x : X) : phase (value ξ x) = ξ x := by
  let z : Circle := ⟨ξ x, mem_sphere_zero_iff_norm.2 (ξ.norm_apply x)⟩
  exact congrArg (fun w : Circle => (w : ℂ)) (FourCircle.exp_angle z)

lemma value_add (ξ : AddChar X ℂ) (x y : X) : value ξ (x+y) = value ξ x + value ξ y := by
  apply phase_injective
  rw [phase_value, phase_add, phase_value, phase_value, AddChar.map_add_eq_mul]

theorem integrate (χ : X → AddChar X ℂ) (hs : ∀ x y, χ x y = χ y x) :
    ∃ q : X → ℂ, Quadratic q ∧ ∀ x t, diff t q x = q t * conj (χ x t) := by
  have hs' (x y : X) : value (χ x) y = value (χ y) x := by
    apply phase_injective
    rw [phase_value, phase_value, hs]
  let B : FourGame.Pairing X :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' _ (value_add (χ x))) (by
      intro x y
      ext1 t
      change value (χ (x+y)) t = value (χ x) t + value (χ y) t
      rw [hs', value_add, hs' t x, hs' t y])
  obtain ⟨u, hu⟩ := FourGame.exists_refinement B hs'
  refine ⟨phase ∘ u, refinement_quadratic hu, ?_⟩
  intro x t
  rw [refinement_diff hu, phase_sub]
  change phase (u t) * conj (phase (value (χ x) t)) = _
  rw [phase_value]
  rfl

open scoped Classical

/-- Projection of the commuting layer to the original group. -/
def base (H : AddSubgroup (Space X)) : centre H →+ X :=
  (AddMonoidHom.fst X (AddChar X ℂ)).comp (inclusion H)

def fibre (H : AddSubgroup (Space X)) (r : centre H) : AddChar X ℂ :=
  (inclusion H r).2

lemma interchange (H : AddSubgroup (Space X)) (u v : centre H) :
    fibre H u (base H v) = fibre H v (base H u) := by
  have he : fibre H u (base H v) * conj (fibre H v (base H u)) = 1 := isotropic H u v
  apply mul_right_cancel₀ (show conj (fibre H v (base H u)) ≠ 0 by
    intro hn
    rw [hn, mul_zero] at he
    exact zero_ne_one he)
  rw [he, char_cancel]

def liftAt (H : AddSubgroup (Space X)) (d : (base H).range) : centre H :=
  Classical.choose (AddMonoidHom.mem_range.mp d.property)

omit [Fintype X] in
lemma liftAt_base (H : AddSubgroup (Space X)) (d : (base H).range) :
    base H (liftAt H d) = d.val :=
  Classical.choose_spec (AddMonoidHom.mem_range.mp d.property)

def sectionChar (H : AddSubgroup (Space X)) (d : (base H).range) : AddChar X ℂ :=
  fibre H (liftAt H d)

lemma section_swap (H : AddSubgroup (Space X)) (d : (base H).range) (r : centre H) :
    sectionChar H d (base H r) = fibre H r d.val := by
  rw [sectionChar, interchange, liftAt_base]

lemma extend_symmetric (H : AddSubgroup (Space X)) (p : X →+ (base H).range) :
    ∃ q : X → ℂ, Quadratic q ∧
      ∀ x t, diff t q x = q t * conj (sectionChar H (p x) (p t).val) := by
  let P := (base H).range.subtype.comp p
  let χ := fun x => (sectionChar H (p x)).compAddMonoidHom P
  apply integrate χ
  intro x y
  change sectionChar H (p x) (p y).val = sectionChar H (p y) (p x).val
  rw [← liftAt_base H (p y), section_swap]
  rfl

end
end FourAnalysis.Inversion
