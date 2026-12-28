module
public import CommutingLifts.CumulantsUnused
public import CommutingLifts.CumulantsStableMacdonald

/-!
# One or more empty inputs, and zero letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Alternant
open Finset Restrictions
open scoped Classical
attribute [local instance] ChainWeight.partType

theorem one_color {M : Type*} [AddCommGroup M] (w : Part 0 → M) :
    (∑ π : Part 0, Series.mu π • w π) = w ⊤ := by
  have : Subsingleton (Part 0) := ⟨fun p q =>
    Setoid.ext fun a b => by rw [Subsingleton.elim a b]; exact iff_of_true (p.refl _) (q.refl _)⟩
  rw [Fintype.sum_subsingleton _ ⊤,Series.mu,← ChainWeight.factorial,ChainWeight.weight_top,
    one_smul]

theorem empty_value {n : ℕ} {V R : Type*} [CommRing R] [Fintype V] [IsEmpty V]
    (w : (V → Fin n) → R) (h : ∀ u, w u = 1) : enumerate w = 1 := by
  let v : V → Fin n := isEmptyElim
  have he : expVec (freq v) = 0 := by
    ext i
    simp [freq]
  rw [enumerate,Fintype.sum_subsingleton _ v,h,he,MvPolynomial.monomial_zero',map_one]

theorem no_value {V R : Type*} [CommRing R] [Fintype V] [Nonempty V]
    (w : (V → Fin 0) → R) : enumerate w = 0 :=
  Fintype.sum_empty _

end Alternant

namespace Grid.Setting
open ColorTable Restrictions Finset Stock Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s n : ℕ}
    (D : g.Setting s)

theorem no_letters [Nonempty V] : D.cumulant 0 = 0 := by
  apply mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr (Alternant.nonzero s))
  rw [← normalization,raw_eq,no_value,mul_zero]

theorem empty [IsEmpty V] (B : g.Setting 0) (n : ℕ) : B.cumulant n = 1 := by
  have hu := B.normalization n
  rw [pow_zero,map_one,one_mul] at hu
  rw [← hu,B.raw_eq]
  apply empty_value
  intro u
  rw [weighted,one_color,value,ite_eq_left (show g.Valid u from
    ⟨fun x => isEmptyElim x,fun x => isEmptyElim x⟩)]
  simp [total,attacks]

end Grid.Setting

namespace Input.Rows
open Alternant Finset Polynomial Ribbon
open scoped Classical
variable {s n H : ℕ} (A : Rows s H)

open Restrictions

theorem no_column (i : Clr s) (hi : ∀ j, A.len i j = 0) (t : A.Column) : A.color t ≠ i := by
  intro e
  have he : A.slot t < univ.sup (A.len (A.color t)) := (show A.Raw from t).2.isLt
  obtain ⟨j,_,hj⟩ := Finset.lt_sup_iff.mp he
  rw [e,hi] at hj
  exact Nat.not_lt_zero _ hj

theorem missing (hs : 0 < s) (i : Clr s) (hi : ∀ j, A.len i j = 0)
    (n : ℕ) : A.cumulant n = 0 := by
  rw [ribbons]
  refine sum_eq_zero fun m _ => ?_
  have h : (m.setup A.color).cumulant n = 0 :=
    (m.setup A.color).missing hs i (fun (v : m.skew.Cell) => A.no_column i hi (show Box A.height from v).1) n
  rw [h,mark,map_zero,mul_zero]

theorem empty (B : Rows 0 H) (hi : ∀ j, B.len none j = 0) (n : ℕ) :
    B.cumulant n = 1 := by
  have : IsEmpty B.Column := ⟨fun t => B.no_column none hi t (Subsingleton.elim _ _)⟩
  have hu := B.normalization n
  rw [pow_zero,map_one,map_one,one_mul] at hu
  rw [← hu,B.raw_eq,numerator_eq]
  apply empty_value
  intro u
  rw [one_color]
  simp [weight,mon,score,major]

end Input.Rows

end Cumulants

end
end CommutingLifts
