module
public import CommutingLifts.CollisionsLabelCompose

/-!
# The actual two-piece tests on the names, including reversal of the internal order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u


namespace Labelled
open Split Regular Motion Bridge

variable {I : Type u} [LinearOrder I] [Fintype I] (A B D : Labelled I)
    {s n t m : ℕ} {K L : Type*} [Field K] [LinearOrder L] [Fintype L]

attribute [local instance high] regionEq


omit [Fintype I]
open Cumulants.Alternant Cumulative

abbrev region (d : Edge I) := pair (A.edge d)
abbrev pairValue (d : Edge I) := A.base.llt (A.region d)
abbrev pairSize (d : Edge I) := Fintype.card (A.grid.Region (A.region d))

def Simple (d : Edge I) := SimpleAt A.base (A.region d) (A.pairSize d)
def SamePairs := ∀ (d : Edge I) (m : ℕ), A.pairValue d m = B.pairValue d m

def Order (d : Edge I) :=
  ∀ a : Fin (B.pairSize d) → ℕ, Antitone a →
    Powers (schurCoeff a (A.pairValue d _)) (schurCoeff a (B.pairValue d _))

def Later (d : Edge I) :=
  ∀ (j : ℕ) (a : Fin (B.pairSize d) → ℕ), Antitone a →
    0 < through j (schurCoeff a (A.pairValue d _)) →
    0 < through j (schurCoeff a (B.pairValue d _))

theorem rectangular (h : Rect.Rectangular A.grid) (d : Edge I) : A.Simple d :=
  Motion.simple_rectangle A.base h (A.edge d)

theorem pair_specialization (d : Edge I) (m : ℕ) :
    MvPolynomial.map Rect.forgetQ (A.pairValue d m) =
      Rect.plain A.grid (A.slot d.val.1) m * Rect.plain A.grid (A.slot d.val.2) m := by
  rw [pairValue,region,Rect.pair_at_one]
  rcases A.edge_order d with h|h
  · rw [h]; rfl
  · rw [h,mul_comm]; rfl

theorem ungraded (hs : SameSingles A B) (d : Edge I) (a : Fin m → ℕ) :
    (schurCoeff a (A.pairValue d m)).eval 1 = (schurCoeff a (B.pairValue d m)).eval 1 := by
  have he (i : I) : Rect.plain A.grid (A.slot i) m = Rect.plain B.grid (B.slot i) m := by
    rw [← Rect.ungraded A.base,hs,Rect.ungraded]
  rw [Rect.at_one,Rect.at_one,pair_specialization,pair_specialization,he,he]

theorem order_of_eq (d : Edge I) (h : ∀ m, A.pairValue d m = B.pairValue d m) :
    A.Order B d := by
  intro a _ i j hi hj
  rw [h, hj] at hi
  have := congrArg Polynomial.natDegree hi
  simpa using this.le

theorem ordered (hs : SameSingles A B) (d : Edge I) (hm : B.Simple d) (hp : A.Order B d) :
    A.Later B d := by
  intro j a ha
  have hn : SimpleAt A.base (A.region d) (B.pairSize d) :=
    fun a ha => (A.ungraded B hs d a).trans_le (hm a ha)
  exact from_powers (A.ungraded B hs d a) (simple_power A.base _ hn a ha)
    (simple_power B.base _ hm a ha) (hp a ha) j

variable {A B} {e : A.V ≃ B.V} (he : ∀ i, B.mark (e i) = A.mark i)

include he in
theorem inside_pair (d : Edge I) (v : A.V) :
    A.region d (A.grid.tag v) ↔ B.region d (B.grid.tag (e v)) := by
  rw [region,region,pair_labels,pair_labels]
  exact (congrArg (pair d) (he v)).symm.to_iff

def inside (d : Edge I) : A.grid.Region (A.region d) ≃ B.grid.Region (B.region d) :=
  Equiv.subtypeEquiv e (inside_pair he d)

theorem transfer (hs : SameSingles A B) (d : Edge I) (hm : B.Simple d) : A.Simple d := by
  rw [Simple,pairSize,Fintype.card_congr (inside (unpack_tag (A.matchBoxes B hs)) d)]
  exact fun a ha => (A.ungraded B hs d a).trans_le (hm a ha)

end Labelled

end Collisions

end
end CommutingLifts
