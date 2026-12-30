module
public import PriceParity.Feedback

@[expose] public section

/-!
# Indecomposable nonlinear factors

A self-adjoint projection splits the phase on its actual image
and kernel. Finiteness then turns a small self-adjoint map into a
nilpotent map. The feedback criterion has no characteristic restriction.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def restrictPhase (f : Phase I X) (P : Submodule K X) : Phase I P :=
  fun w => f (fun i => (w i).val)

def NoSplit (L : J → I → K) (f : Phase I X) : Prop :=
  ∀ P Q : Submodule K X, IsCompl P Q →
    AffineEq L (together (restrictPhase f P) (restrictPhase f Q)) f →
      P = ⊥ ∨ Q = ⊥

def Quadratic (L : J → I → K) (f : Phase I X) : Prop :=
  Small L f (1 : End K X)

variable {f : Phase I X} {A B : End K X}

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma image_ker (ha : IsIdempotentElem A) :
    IsCompl (LinearMap.range A) (LinearMap.ker A) := by
  rw [← A.ker_rangeRestrict]
  apply LinearMap.isCompl_of_proj
  rintro ⟨_,x,rfl⟩
  exact Subtype.ext (LinearMap.congr_fun ha x)

lemma val_restrict (f : Phase I X) (P : Submodule K X) (x : Route L U P) :
    val (restrictPhase f P) x = val f (post P.subtype x) := rfl

lemma Transfer.split (h : Transfer L f f A A) (ha : IsIdempotentElem A) :
    AffineEq L (together (restrictPhase f (LinearMap.range A))
      (restrictPhase f (LinearMap.ker A))) f := by
  let P := LinearMap.range A
  let Q := LinearMap.ker A
  let e := P.prodEquivOfIsCompl Q (image_ker ha)
  let x := identity (X := P × Q) L
  let u := post P.subtype (fst x)
  let v := post Q.subtype (snd x)
  have hu : post A u = u := by
    apply Subtype.ext
    funext w i
    obtain ⟨z,hz⟩ := (fst x).val w i |>.property
    change A ((fst x).val w i).val = ((fst x).val w i).val
    rw [← hz]
    exact LinearMap.congr_fun ha z
  have hv : post A v = 0 := by
    apply Subtype.ext
    funext w i
    exact LinearMap.mem_ker.mp ((snd x).val w i).property
  have h0 := h.act u v
  rw [hu,hv,polar_zero_right,polar,sub_sub,sub_eq_zero] at h0
  refine ⟨e,0,?_⟩
  have he : post e.toLinearMap x + fixed L 0 = u + v := by
    rw [show (fixed L 0 : Route L (P × Q) X) = 0 from rfl,add_zero]
    rfl
  change val (together (restrictPhase f P) (restrictPhase f Q)) x =
    val (affine f e.toLinearMap 0) x
  rw [val_affine,he,val_together,val_restrict,val_restrict]
  exact h0.symm

lemma NoSplit.projection (hf : NoSplit L f) (h : Transfer L f f A A)
    (ha : IsIdempotentElem A) : A = 0 ∨ A = 1 := by
  rcases hf _ _ (image_ker ha) (h.split ha) with h₀|h₁
  · exact Or.inl (LinearMap.range_eq_bot.mp h₀)
  right
  exact LinearMap.ext fun x => LinearMap.ker_eq_bot.mp h₁ (LinearMap.congr_fun ha x)

variable [Finite X]

theorem NoSplit.nilpotent (hf : NoSplit L f) (hn : ¬ Quadratic L f)
    (h : Transfer L f f A A) (hs : Small L f A) : IsNilpotent A := by
  have : Finite (End K X) := end_finite
  obtain ⟨n,hp,he⟩ := idempotent_power A
  rcases hf.projection (h.pow n) he with h0|h1
  · exact ⟨n,h0⟩
  have hh := hs.pow n hp
  rw [h1] at hh
  exact (hn hh).elim

theorem NoSplit.feedback (hf : NoSplit L f) (hn : ¬ Quadratic L f)
    (h : Transfer L f f A B) (ha : Small L f A) (hb : Small L f B) :
    IsUnit (1-A) ∧ IsUnit (1-B) := by
  obtain ⟨ht,hs⟩ := h.feedback ha hb
  exact feedback_units (hf.nilpotent hn ht hs)

end
end PhasePrices.Parity
