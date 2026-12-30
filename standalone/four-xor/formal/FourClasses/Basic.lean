module

public import FourGame.Diagonal

@[expose] public section

/-!
# Data for local phase classes

The coordinates of a point are the two left questions. FourGame stores
the four unsigned pairings. Its total multiplier subtracts the last two.
-/

noncomputable section
namespace FourClasses

open FourGame

variable {G : Type*} [AddCommGroup G]

def Admissible (D : Diagonal G) (A : Pairing G) : Prop :=
  (∀ x, A x x = 0) ∧ (∀ x, A (D.M x) x = 0)

def Balanced (D : Diagonal G) (P : Pairing G) : Prop :=
  ∀ x y, P (D.M x) y = P x (D.M y)

def Polarizes (D : Diagonal G) (A : Pairing G) (B : Fin 4 → Pairing G) : Prop :=
  ∀ i x y, alt (B i) x y = D.forms A (A.comp D.M.toAddMonoidHom) i x y

def Local (D : Diagonal G) (q : G × G → Angle) : Prop :=
  ∃ f : Fin 4 → G → Angle, ∀ x,
    q x = f 0 x.1 + f 1 x.2 + f 2 (D.u x) + f 3 (D.v x)

def Kernel (D : Diagonal G) (A : Pairing G) : Prop :=
  ∃ P : Pairing G, (∀ x y, alt P x y = A x y) ∧ Balanced D P

/-- A phase represents A if it differs from a refinement of one system
of polarizations by a sum of four local phases. -/
def Represents (D : Diagonal G) (A : Pairing G) (s : G × G → Angle) : Prop :=
  ∃ B q, Polarizes D A B ∧ Refines (D.table B).total q ∧ Local D (s - q)

def skewPart (P : Pairing G) : Pairing G := P - P.flip

theorem skewPart_apply (P : Pairing G) (x y : G) :
    skewPart P x y = alt P x y := rfl

/-- The right summands expressed in left coordinates. -/
def R (u : G) : G × G := (u,u)

def S (D : Diagonal G) (v : G) : G × G := (-D.M v,v)

theorem vR (D : Diagonal G) (u : G) : D.v (R u) = 0 := by
  apply D.U.injective
  rw [D.apply_v, map_zero]
  exact sub_self _

theorem uR (D : Diagonal G) (u : G) : D.u (R u) = u := by
  have h := D.snd_eq (R u)
  rw [vR, add_zero] at h
  exact h.symm

theorem vS (D : Diagonal G) (v : G) : D.v (S D v) = v := by
  apply D.U.injective
  rw [D.apply_v, D.hU]
  exact sub_neg_eq_add _ _

theorem uS (D : Diagonal G) (v : G) : D.u (S D v) = 0 := by
  change v - D.v (S D v) = 0
  rw [vS, sub_self]

theorem decompose (D : Diagonal G) (x : G × G) : R (D.u x) + S D (D.v x) = x := by
  refine Prod.ext ?_ (D.snd_eq x).symm
  simpa only [R, S, Prod.fst_add, sub_eq_add_neg] using (D.fst_eq x).symm

end FourClasses
end
