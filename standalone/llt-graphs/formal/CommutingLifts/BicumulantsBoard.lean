module
public import CommutingLifts.BicumulantsWord

/-!
# Integral pairings before and after refinement
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

/-- Coordinates on a disjoint family of Ferrers diagrams. Parameters for
different tags may coincide, as they do after splitting off rows. -/
structure Board (B G R : Type*) extends Packed B G where
  x : G → ℕ → R
  y : G → ℕ → R

namespace Board

open Matrix Equiv
variable {B G R : Type*} [CommRing R] [Fintype B] (D : Board B G R)

def X (i : B) := D.x (D.tag i) (D.pos i).1
def Y (i : B) := D.y (D.tag i) (D.pos i).2
def denom := D.delta D.x D.y

def entry (u : Word B G) (σ : Perm B) := u.eval D.X D.Y D.tag σ

def alt (u : Word B G) : R := ∑ σ : Perm B, ((Perm.sign σ : ℤ) : R) * D.entry u σ

def residue (u : Word B G) : R := (D.series D.x D.y u.whereTo u.exp).det

def vol := Packed.size D.pos

theorem factor (u : Word B G) : D.alt u = D.residue u * D.denom := by
  rw [residue,denom,← Packed.raw_det,det_apply',alt]
  apply sum_congr rfl
  intro σ _
  rw [entry,D.word_raw D.x D.y D.X D.Y (fun _ => rfl) (fun _ => rfl)]

theorem leading (u : Word B G) (h : total u.wt ≤ D.vol) :
    D.residue u = (D.trace u.whereTo u.exp : R) :=
  D.toPacked.leading _ _ _ _ (u.wt_total ▸ h)

/-- Fine assignments determine coarse assignments. -/
def Refines (E : Board B G R) : Prop :=
  D.X = E.X ∧ D.Y = E.Y ∧ ∃ f : G → G, ∀ i, E.tag i = f (D.tag i)

omit [CommRing R] [Fintype B] in
theorem self_refines : D.Refines D := ⟨rfl,rfl,id,fun _ => rfl⟩

def pair (E : Board B G R) (u v : Word B G) : R :=
  ∑ σ : Perm B, ((Perm.sign σ : ℤ) : R) * D.entry u σ * E.entry v σ

theorem pair_symm (E : Board B G R) (u v : Word B G) :
    D.pair E u v = E.pair D v u := by
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

theorem pair_aux (E : Board B G R) (u v : Word B G)
    (hx : D.X = E.X) (hy : D.Y = E.Y) (f : G → G) (hf : ∀ i, E.tag i = f (D.tag i)) :
    D.pair E u v = if v.whereTo = f ∘ u.whereTo then D.alt (u.plus v) else 0 := by
  unfold pair
  split
  · rename_i ha
    apply sum_congr rfl
    intro σ _
    rw [mul_assoc,entry,entry,← hx,← hy,u.eval_mul _ _ _ _ _ f hf,ite_eq_left ha]
    rfl
  · rename_i ha
    refine sum_eq_zero fun σ _ => ?_
    rw [mul_assoc,entry,entry,← hx,← hy,u.eval_mul _ _ _ _ _ f hf,ite_eq_right ha,mul_zero]

theorem pair_dvd {E : Board B G R} (h : D.Refines E) (u v : Word B G) :
    D.denom ∣ D.pair E u v := by
  obtain ⟨hx,hy,f,hf⟩ := h
  rw [D.pair_aux E u v hx hy f hf]
  split
  · rw [D.factor]
    exact dvd_mul_left _ _
  · exact dvd_zero _

def top (u v : Word B G) : ℤ :=
  if v.whereTo = u.whereTo then D.trace u.whereTo (u.plus v).exp else 0

theorem top_pair (u v : Word B G) (h : total u.wt + total v.wt ≤ D.vol) :
    D.pair D u v = D.denom * (D.top u v : R) := by
  have ht : total (u.plus v).wt ≤ D.vol := by rwa [Word.wt_plus,total_add]
  rw [D.pair_aux D u v rfl rfl id (fun _ => rfl),top,Function.id_comp]
  split
  · rw [factor,leading _ _ ht,mul_comm]
    rfl
  · rw [Int.cast_zero,mul_zero]

omit [CommRing R] in
theorem top_zero (u v : Word B G) (h : total u.wt + total v.wt ≠ D.vol) :
    D.top u v = 0 := by
  unfold top
  split
  · refine sum_eq_zero fun σ _ => ?_
    split
    · rename_i ht
      apply False.elim
      apply h
      rw [← total_add,← Word.wt_plus,Word.wt_total,Packed.size,vol,Packed.size,
        ← Equiv.sum_comp σ (fun i => total ((u.plus v).exp i))]
      exact sum_congr rfl fun i _ => congrArg total (ht i).2
    · rfl
  · rfl

end Board

end Bicumulants

end
end CommutingLifts
