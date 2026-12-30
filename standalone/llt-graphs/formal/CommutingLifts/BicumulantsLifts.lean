module
public import CommutingLifts.BicumulantsSubstitution
public import CommutingLifts.BicumulantsSymmetries

/-!
# Simultaneous lifts of parameter changes through every subdiagram
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

variable {I : Type*} [Field K] [Fintype I] [Fintype B] (T : Filtered B I K)

variable (J : S.Minors T) {s : ℕ} (W : Wedge h v s) (u : C → K) (w : H → K)
open Node Coordinate

open Equiv Scale

def reparam (a b : K) (π : Perm C) (ρ : Perm H) :
    Param C H K →ₐ[K] Param C H K :=
  aeval (Sum.elim (fun i => MvPolynomial.C a * X (.inl (π i)))
    (fun j => MvPolynomial.C b * X (.inr (ρ j))))

theorem lifts (a b : K) (t : Fin s → K) (π : Perm C) (ρ : Perm H)
    (hc : ∀ i, S.horizontal (π i) = S.horizontal i)
    (hr : ∀ j, S.vertical (ρ j) = S.vertical j)
    (hx : ∀ i, S.height (π i) = S.height i)
    (hy : ∀ j, S.width (ρ j) = S.width j)
    (h₁ : ∀ i, MvPolynomial.C a * loc (W.col (S.horizontal i)) (u (π i)) =
      dilate t (loc (W.col (S.horizontal i)) (u i)))
    (h₂ : ∀ j, MvPolynomial.C b * loc (W.row (S.vertical j)) (w (ρ j)) =
      dilate t (loc (W.row (S.vertical j)) (w j))) :
    (S.system T J W).Lifts (S.subst W u w) t a b := by
  obtain ⟨σ,hσ,hσ'⟩ := S.move π ρ hx hy
  let f := reparam a b π ρ
  have he : (S.subst W u w).comp f = (dilate t).comp (S.subst W u w) := by
    apply MvPolynomial.algHom_ext
    rintro (i|j)
    · simp only [AlgHom.comp_apply,subst,f,reparam,aeval_X,Sum.elim_inl,map_mul,aeval_C,
        point,hc]
      exact h₁ i
    · simp only [AlgHom.comp_apply,subst,f,reparam,aeval_X,Sum.elim_inr,map_mul,aeval_C,
        point,hr]
      exact h₂ j
  refine ⟨f,σ,fun v => DFunLike.congr_fun he v,fun p => ?_⟩
  change (S.families K (W.split p)).Compatible f σ a b
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simp only [families,Shape.board,Shape.packed,hσ,hσ',block,hc,hr]
  · rw [families,Shape.at_x,Shape.at_x,hσ]
    simp only [f,reparam,aeval_X,Sum.elim_inl]
    rfl
  · rw [families,Shape.at_y,Shape.at_y,hσ']
    simp only [f,reparam,aeval_X,Sum.elim_inr]
    rfl

end Painted

end Bicumulants

end
end CommutingLifts
