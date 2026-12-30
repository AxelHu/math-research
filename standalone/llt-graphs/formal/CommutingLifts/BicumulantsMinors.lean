module
public import CommutingLifts.BicumulantsPainted
public import CommutingLifts.BicumulantsRotation

/-!
# From scalar minors on the actual subdiagrams to a common cover
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

namespace Packed
variable {B G K I : Type*} [Fintype B] [Field K] [Fintype I]
  (D : Packed B G) (T : Filtered B I K)

/-- A board with the given exponent diagram. The top pairing never sees its coordinates. -/
def blank : Board B G ℤ := ⟨D,0,0⟩

structure Minor where
  rows : I → Word B G
  cols : I → Word B G
  full : (T.scalar D.blank rows cols).det ≠ 0

end Packed

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

variable {I : Type*} [Field K] [Fintype I] [Fintype B] (T : Filtered B I K)

abbrev Minors := ∀ p, (S.diagrams p).Minor T

variable (J : S.Minors T)

def degree (p : Part h × Part v) (j : I) := ((J p).cols j).wt

def stage (p : Part h × Part v) : Frame T (Clr h × Clr v) (Param C H K) where
  D := S.families K p
  dual := (J p).rows
  basis := (J p).cols
  ne := S.ne p
  full := (J p).full

variable {s : ℕ} (W : Wedge h v s)

def system : Arrangement T (Clr h × Clr v) (Param C H K) s where
  stage p := S.stage T J (W.split p)
  refine he := S.refine (W.mono he)

open Coordinate

theorem good (p q : Part s) (hl : p ≤ q) (φ : Param C H K →ₐ[K] Pol K s)
    (P : Set (Pol K s)) (U : Submonoid (Param C H K)) (hu : ∀ a ∈ U, φ a ∉ P)
    (hc : Line.separated (block S.horizontal (W.split p).1)
      (block S.horizontal (W.split q).1) (fun i => X (.inl i)) U)
    (hr : Line.separated (block S.vertical (W.split p).2)
      (block S.vertical (W.split q).2) (fun j => X (.inr j)) U) :
    (S.system T J W).GoodAt φ p q P := by
  obtain ⟨a,ha,hm⟩ := S.change_ratio _ _ _ _ _ _
    (block_finer _ (W.mono hl).1) (block_finer _ (W.mono hl).2) U hc hr
  exact ⟨a,ha,hu a hm⟩

theorem positive [CharZero K] (φ : Param C H K →ₐ[K] Pol K s)
    (A : Scale s) (ζ : Fin s → K) (hg : (S.system T J W).Generic φ)
    (hc : (S.system T J W).Cuts φ) (hr : (S.system T J W).Periodic φ A ζ) :
    ∃ Q : Bivar, (∀ d, 0 ≤ Q.coeff d) ∧
      (∏ i, A.factor i) * Q = Wedge.alternating (S.degree T J) :=
  W.positivity (S.degree T J) ((S.system T J W).cover φ hg) A
    ((S.system T J W).away φ hg hc) ((S.system T J W).degree φ hg A ζ hr)

end Painted

end Bicumulants

end
end CommutingLifts
