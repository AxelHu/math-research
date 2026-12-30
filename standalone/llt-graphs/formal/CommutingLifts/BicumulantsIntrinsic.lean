module
public import CommutingLifts.BicumulantsMultiplicity
public import CommutingLifts.BicumulantsTwoAxes

/-!
# The two-axis identity for the intrinsic projected apolar characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv Matrix Restrictions ChainWeight AddMonoidAlgebra
namespace Packed
open Convolution
variable {B G K I J : Type*} [Fintype B] [Field K]
  (D : Packed B G) (c : Perm B → K)

theorem support_le (d : Bi) (hd : D.mult c d ≠ 0) : d ≤ D.bidegree := by
  by_contra h
  apply hd
  apply Nat.eq_zero_of_le_zero
  apply csSup_le'
  rintro n ⟨u,v,he,hf⟩
  by_contra! hn
  let j : Fin n := ⟨0,hn⟩
  obtain ⟨i,hi⟩ := D.in_column c u v (same_det hf) j
  exact h (by rw [← hi,he]; exact ⟨Nat.le_add_left _ _,Nat.le_add_left _ _⟩)

def polynomial : Bivar :=
  ofCoeff (Finsupp.ofSupportFinite (fun d => (D.mult c d : ℤ)) <| by
    apply (Set.finite_Iic D.bidegree).subset
    intro d hd
    exact D.support_le c d fun he => hd (by simp [he]))

theorem rank_poly [CharZero K] [Fintype I] (u v : I → Word B G)
    (hf : (D.gram c u v).det ≠ 0) (hr : Fintype.card I = (op c).rank) :
    D.polynomial c = character (fun j => (v j).wt) := by
  apply AddMonoidAlgebra.ext
  ext d
  change (D.mult c d : ℤ) = _
  rw [D.mult_eq c u v d hf hr,character_coeff,Fintype.card_subtype]
  simp

theorem counts [CharZero K] (J : D.Minor (filtered c)) :
    D.polynomial c = character (fun j => (J.cols j).wt) := by
  have hh : (D.gram c J.rows J.cols).det ≠ 0 := same_det J.full
  exact D.rank_poly c J.rows J.cols (same_det hh) (Fintype.card_fin _)

end Packed

/-- The n! theorem used here, for finite lower ideals labeled by subsets
of a fixed box set. This is a proposition, not a declared axiom. -/
def FactorialInput (K B : Type*) [Field K] : Prop :=
  ∀ (s : Set B) [Fintype s] (e : s → Bi), Function.Injective e →
    (∀ i a, a ≤ e i → ∃ j, e j = a) → HasFactorial K e

namespace Packed
variable {B G K : Type*} [Fintype B] [Fintype G] [Field K] (D : Packed B G)

theorem components (hf : FactorialInput K B) : D.complete K :=
  D.exhaust fun g => hf {i | D.tag i = g} (D.inside g)
    (D.piece_injective g) (D.piece_lower g)

end Packed

namespace Painted
open Restrictions MvPolynomial

variable {B C H K : Type*} [LinearOrder C] [LinearOrder H] [Fintype C] [Fintype H]
  {h v : ℕ} (S : Painted B C H h v)

variable [Fintype B] [Field K] (c : Perm B → K)
attribute [local instance] ChainWeight.partType

/-- Numerator with no references to interpolation, choices of minors or rotations. -/
def numerator : Bivar :=
  ∑ p : Part h, ∑ q : Part v, (weight p * weight q) • (S.diagrams (p,q)).polynomial c

theorem projected [CharZero K] [IsAlgClosed K]
    (hf : FactorialInput K B) (hc : Convolution.op c * Convolution.op c = Convolution.op c)
    (d : Fin h → ℕ) (e : Fin v → ℕ) (hd : ∀ i, 0 < d i) (he : ∀ j, 0 < e j)
    (hx : Wedge.allowed S.horizontal S.height d)
    (hy : Wedge.allowed S.vertical S.width e) :
    ∃ Q : Bivar, (∀ m, 0 ≤ Q.coeff m) ∧ denominator d e * Q = S.numerator c := by
  let T := Convolution.filtered c
  let J : S.Minors T :=
    fun p => Classical.choice ((S.diagrams p).has_minor c hc ((S.diagrams p).components hf))
  obtain ⟨Q,hQ,h⟩ := S.from_minors T J d e hd he hx hy
  refine ⟨Q,hQ,h.trans ?_⟩
  unfold Wedge.alternating numerator
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro q _
  rw [(S.diagrams (p,q)).counts c (J (p,q))]
  rfl

end Painted

end Bicumulants

end
end CommutingLifts
