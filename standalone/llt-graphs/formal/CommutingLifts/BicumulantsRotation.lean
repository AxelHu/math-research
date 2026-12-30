module
public import CommutingLifts.BicumulantsEquivariant
public import CommutingLifts.BicumulantsArrangement

/-!
# Equivariant substitutions give the required bidegrees and periods
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Arrangement
open Equiv Matrix Restrictions Coordinate
variable {B I K G R : Type*} [Fintype I] [Field K] [Fintype B]
  [CommRing R] [IsDomain R] [Algebra K R] {T : Filtered B I K}
  {s : ℕ} (Z : Arrangement T G R s) (φ : R →ₐ[K] Pol K s)
open MvPolynomial Scale

/-- A dilation downstairs lifts to a change of parameters upstairs and
a common permutation of positions, valid for every partition. -/
def Lifts (t : Fin s → K) (a b : K) : Prop :=
  ∃ f : R →ₐ[K] R, ∃ σ : Perm B, (∀ r, φ (f r) = dilate t (φ r)) ∧
    ∀ p, (Z.stage p).D.Compatible f σ a b

theorem change_entry {t : Fin s → K} {a b : K} (h : Z.Lifts φ t a b)
    (p q : Part s) (hp : p ≤ q) (i j : I) :
    C (power a b ((Z.stage p).weight i)) * dilate t (Z.step φ p q hp i j) =
      C (power a b ((Z.stage q).weight j)) * Z.step φ p q hp i j := by
  obtain ⟨f,σ,hφ,hs⟩ := h
  have he := congrArg φ
    ((Z.stage p).equivariant (Z.stage q) (Z.refine hp) f σ a b (hs p) (hs q) i j)
  rw [map_mul,map_mul,φ.commutes,φ.commutes,hφ] at he
  exact he

def Periodic (A : Scale s) (ζ : Fin s → K) : Prop :=
  (∀ i, IsPrimitiveRoot (ζ i) (A.order i)) ∧
  (∀ a b : K, Z.Lifts φ (A.axes a b) a b) ∧
    ∀ i, Z.Lifts φ (pulse i (ζ i)) 1 1

theorem degree [CharZero K] (hg : Z.Generic φ) (A : Scale s) (ζ : Fin s → K)
    (h : Z.Periodic φ A ζ) :
    (Z.cover φ hg).Graded A (fun p => (Z.stage p).weight) := by
  intro p i j
  apply A.balanced ζ h.1 (fun a b => Z.change_entry φ (h.2.1 a b) ⊥ p bot_le i j)
  intro k
  simpa only [power,one_pow,one_mul,map_one] using Z.change_entry φ (h.2.2 k) ⊥ p bot_le i j

end Arrangement

end Bicumulants

end
end CommutingLifts
