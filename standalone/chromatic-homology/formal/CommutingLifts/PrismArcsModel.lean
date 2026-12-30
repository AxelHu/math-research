module
public import CommutingLifts.PrismArcsPath
public import Mathlib.Algebra.Polynomial.Div

/-!
# All ladder overlaps, including the universal integral parameter ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PrismArcs

open Finset
open scoped Classical

variable {S : Type*} [CommRing S]

def baseModel {M : Type*} [AddCommGroup M] [Module S M]
    (a b : S) (h : ∀ z : M, z = 0) : M ≃ₗ[S] (Fin 0 → Residue a b) := by
  letI : Subsingleton M := ⟨fun x y => (h x).trans (h y).symm⟩
  exact LinearEquiv.ofSubsingleton _ _

def terms (n : ℕ) : ℕ := if n % 2 = 0 then n / 4 else 0

def resize (a b : S) {n m : ℕ} (e : n = m) :
    (Fin n → Residue a b) ≃ₗ[S] (Fin m → Residue a b) :=
  LinearEquiv.piCongrLeft S (fun _ => Residue a b) (finCongr e)

variable {a b : S}

def startModelT (a b : S) : overlap a b 0 ≃ₗ[S] (Fin 0 → Residue a b) :=
  baseModel a b (startT a b)

def startModelL (a b : S) :
    ((path a b 0).board.L S).Space ≃ₗ[S] (Fin 0 → Residue a b) :=
  baseModel a b (startL a b)

def startModelD (a b : S) :
    ((path a b 0).board.D S).Space ≃ₗ[S] (Fin 0 → Residue a b) :=
  baseModel a b (startD a b)

def startModelK (a b : S) :
    ((path a b 0).board.K S).Space ≃ₗ[S] (Fin 0 → Residue a b) :=
  baseModel a b (startK a b)

attribute [local irreducible] path

namespace RegularPair

/-- All returns, ungraded. The open path has n steps, so closing once more
gives m = n+1 rungs. The multiplicity is floor((m-1)/4) for odd m and zero for even m. -/
def model (r : RegularPair a b) :
    (n : ℕ) → overlap a b n ≃ₗ[S] (Fin (terms n) → Residue a b)
  | 0 => startModelT a b
  | 1 => (crossPath a b 0).trans (startModelL a b)
  | 2 => (crossPath a b 1).trans ((oppositePath a b 0).trans (startModelD a b))
  | 3 => (crossPath a b 2).trans ((oppositePath a b 1).trans
      ((exchangePath a b 0).trans (startModelK a b)))
  | Nat.succ (Nat.succ (Nat.succ (Nat.succ n))) => by
    by_cases e : n % 2 = 0
    · have ht : (terms n).succ = terms n.succ.succ.succ.succ := by unfold terms; split_ifs <;> omega
      exact (r.fourEven n e).trans
        (((LinearEquiv.refl S _).prodCongr (model r n)).trans
          ((Fin.consLinearEquiv S (fun _ => Residue a b)).trans (resize a b ht)))
    · have ht : terms n = terms n.succ.succ.succ.succ := by unfold terms; split_ifs <;> omega
      exact (r.fourOdd n (by omega)).trans ((model r n).trans (resize a b ht))

end RegularPair

open Polynomial

variable (k : Type*) [CommRing k]

theorem axesRegular : RegularPair (X : k[X][X]) (C X) where
  first z e := isRegular_X.left (e.trans (mul_zero _).symm)
  second g h e := by
    have hz : X * g.coeff 0 = 0 := by
      rw [← coeff_C_mul,e,coeff_X_mul_zero]
    obtain ⟨z,hz'⟩ := X_dvd_iff.mpr (isRegular_X.left (hz.trans (mul_zero _).symm))
    refine ⟨z,hz'.symm,isRegular_X.left ?_⟩
    dsimp only
    rw [← e,hz']
    ring

/-- In particular one may take k = ℤ. No restriction on residue characteristics. -/
def polynomialModel (n : ℕ) :
    overlap (X : k[X][X]) (C X) n ≃ₗ[k[X][X]]
      (Fin (terms n) → Residue (X : k[X][X]) (C X)) :=
  (axesRegular k).model n

end PrismArcs

end
end CommutingLifts
