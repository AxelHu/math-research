module

public import FourLower.Exact

@[expose] public section

/-!
# The bilinear optimum and the four-player normalization

The first two tests are prescribed quadratic phases. Both remaining
tests can simultaneously be quadratic without decreasing the optimum.
-/

noncomputable section

namespace FourLower

open Finset FourGame FourAnalysis
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W] [Fintype X] [Fintype W]
    {R S : X →+ W} {q : X → ℂ} {p t : W → ℂ}
    (h : Coordinates R S) (A B : X →+ W)
    (hq : Quadratic q) (hp : Quadratic p) (ht : Quadratic t)
    (F : Pairing W)
    (he : ∀ x y, polar (quadratic_twist A B hq hp ht) (h.lift x) (h.symm.lift y) =
      -F x y)

omit [Fintype W] in
theorem twist_value (r s : W → ℂ) :
    bias A B R S q p t r s =
      ‖𝔼 z, r (R z) * (twist A B q p t z * s (S z))‖ := by
  unfold bias
  congr 1
  apply expect_congr rfl
  intro x _
  unfold twist
  ring

include he in
theorem attain_twist :
    ∃ r s : W → ℂ, Quadratic r ∧ Quadratic s ∧
      bias A B R S q p t r s = Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹) := by
  obtain ⟨r,s,hr,hs,ho⟩ := attain_two h (quadratic_twist A B hq hp ht) F he
  exact ⟨r,s,hr,hs,(twist_value A B r s).trans ho⟩

include he in
theorem exact_twist :
    IsGreatest {v : ℝ | ∃ r s : W → ℂ, Bounded r ∧ Bounded s ∧
      bias A B R S q p t r s = v} (Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹)) := by
  simp only [twist_value]
  exact exact_two h (quadratic_twist A B hq hp ht) F he

def offDiagonal (F : Pairing W) : Pairing (W × W) :=
  ((F.comp (AddMonoidHom.fst W W)).flip.comp (AddMonoidHom.snd W W)).flip

omit [Fintype W] in
theorem off_refinement :
    Refines (offDiagonal F + (offDiagonal F).flip) (fun z => -F z.1 z.2) := by
  intro x y
  change -F x.1 x.2 + -F y.1 y.2 = -F (x.1+y.1) (x.2+y.2) +
    (F x.1 y.2 + F y.1 x.2)
  simp only [map_add,AddMonoidHom.add_apply]
  abel

theorem bilinear_negative (F : Pairing W) :
    IsGreatest {v : ℝ | ∃ r s : W → ℂ, Bounded r ∧ Bounded s ∧
      ‖𝔼 x, 𝔼 y, r x * (phase (-F x y) * s y)‖ = v}
      (Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹)) := by
  have hc : Coordinates (AddMonoidHom.fst W W) (AddMonoidHom.snd W W) :=
    Function.bijective_id
  let hu := off_refinement F
  have hh (x y : W) : polar (refinement_quadratic hu) (hc.lift x) (hc.symm.lift y) =
      -F x y := by
    have hx : hc.lift x = (x,0) := Prod.ext (hc.first_lift _) (hc.second_lift _)
    have hy : hc.symm.lift y = (0,y) := Prod.ext (hc.symm.second_lift _) (hc.symm.first_lift _)
    rw [hx,hy, refinement_polar hu]
    change -(F x y + F 0 0) = _
    rw [map_zero,add_zero]
  have ho := exact_two hc (refinement_quadratic hu) F hh
  simp only [mean_prod, AddMonoidHom.fst_apply, AddMonoidHom.snd_apply,
    Function.comp_apply] at ho
  exact ho

theorem bilinear (F : Pairing W) :
    IsGreatest {v : ℝ | ∃ r s : W → ℂ, Bounded r ∧ Bounded s ∧
      ‖𝔼 x, 𝔼 y, r x * (phase (F x y) * s y)‖ = v}
      (Real.sqrt ((Nat.card (Set.range F) : ℝ)⁻¹)) := by
  have hr : Set.range (⇑(-F)) = Set.range F := by
    have hfn : (⇑(-F)) = F ∘ (fun x => -x) := by
      funext x
      simp only [Function.comp_apply,map_neg,AddMonoidHom.neg_apply]
    rw [hfn]
    exact (Equiv.neg W).surjective.range_comp F
  have ho := bilinear_negative (-F)
  simp only [hr, AddMonoidHom.neg_apply, neg_neg] at ho
  exact ho

end FourLower
