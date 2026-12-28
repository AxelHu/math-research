module
public import CommutingLifts.CumulantsPlane
public import CommutingLifts.CumulantsLLT

/-!
# Ordinary skew shapes given by two partitions in column notation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

/-- The ordinary input by outer and inner column lengths, padded with
zero columns up to a common width. -/
structure ColumnShapes (T : Type*) (n : ℕ) where
  outer : T → Fin n → ℕ
  inner : T → Fin n → ℕ
  outside : ∀ t, Antitone (outer t)
  inside : ∀ t, Antitone (inner t)
  included : ∀ t x, inner t x ≤ outer t x

namespace ColumnShapes

variable {T : Type*} {n : ℕ} (A : ColumnShapes T n)

abbrev Box := {b : T × Fin n × ℕ //
  A.inner b.1 b.2.1 < b.2.2 ∧ b.2.2 ≤ A.outer b.1 b.2.1}

instance boxes [Fintype T] : Fintype A.Box := by
  classical
  let f := fun v : A.Box =>
    (⟨v.val.1, v.val.2.1, ⟨v.val.2.2, Nat.lt_succ_of_le v.property.2⟩⟩ :
      (t : T) × (x : Fin n) × Fin (A.outer t x + 1))
  refine Fintype.ofInjective f ?_
  intro u v he
  have e := congrArg (fun p : (t : T) × (x : Fin n) × Fin (A.outer t x + 1) =>
    (p.1,p.2.1,p.2.2.val)) he
  exact Subtype.ext e

def skew : Skew A.Box T where
  tag u := u.val.1
  x u := u.val.2.1.val
  y u := u.val.2.2
  unique := by
    intro u v ht hx hy
    exact Subtype.ext (Prod.ext ht (Prod.ext (Fin.ext (by exact_mod_cast hx))
      (by exact_mod_cast hy)))
  rectangle := by
    intro u v ht x y hx hx' hy hy'
    let i : Fin n := ⟨x.toNat, by omega⟩
    have hi : u.val.2.1 ≤ i := Fin.le_def.mpr (by dsimp [i]; omega)
    have hi' : i ≤ v.val.2.1 := Fin.le_def.mpr (by dsimp [i]; omega)
    have hu := (A.inside _ hi).trans_lt u.property.1
    have hv := v.property.2.trans (A.outside _ hi')
    rw [← ht] at hv
    refine ⟨⟨(u.val.1,i,y.toNat),?_,?_⟩,rfl,?_,?_⟩
    · exact lt_of_lt_of_le hu (show u.val.2.2 ≤ y.toNat by omega)
    · exact le_trans (show y.toNat ≤ v.val.2.2 by omega) hv
    · change (x.toNat : ℤ) = x
      omega
    · change (y.toNat : ℤ) = y
      omega

open Restrictions ColorTable

variable [LinearOrder T] [Fintype T] {s : ℕ}

def input (c : T → Clr s) (b : Pairs T → ℕ)
    (h : ∀ t, b t ≤ A.skew.grid.minimum t) : A.skew.grid.Setting s := ⟨c,b,h⟩

/-- No given column order, path data, spline data or representation
is needed. All come from the two partitions of each component. -/
theorem realization (K : Type*) [Field K] [CharZero K]
    (c : T → Clr s) (b : Pairs T → ℕ) (h : ∀ t, b t ≤ A.skew.grid.minimum t) :
    let D := A.input c b h
    ∃ N : ℕ, (∀ d, Module.Finite K (D.RSpace d K)) ∧
      (∀ d, N < d → Subsingleton (D.RSpace d K)) ∧
      ∀ (L : Type) [LinearOrder L] [Fintype L] (v : A.skew.Cell → L),
        (Polynomial.X-1)^s * D.frobPoly K N v = D.alternating v :=
  (A.input c b h).LLT K

end ColumnShapes

end Cumulants

end
end CommutingLifts
