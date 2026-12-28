module
public import CommutingLifts.ModularDefectColumn

/-!
# Power substitution on the terminal path, including zero exponents
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Cumulants

namespace Board

variable {n m : ℕ}


variable (K : Type*) [Field K] (d : ℕ → ℕ) (J : ℕ)

def atNat (i : ℕ) : Pol (Fin n) K :=
  if h : i < n then MvPolynomial.X ⟨i,h⟩ else 0

theorem at_vertex (i : Fin n) : atNat (n := n) K i.val = MvPolynomial.X i := by
  simp [atNat]

def potential (i : Fin n) : Pol (Fin n) K :=
  -atNat K (min i.val J) -
    ∑ r ∈ range i.val, if J ≤ r then
        (atNat K (r+1) - atNat K r)^(d (r+1)) else 0

theorem potential_front (i : Fin n) (hi : i.val ≤ J) :
    potential K d J i = -MvPolynomial.X i := by
  unfold potential
  rw [min_eq_left hi, at_vertex, sum_eq_zero, sub_zero]
  intro r hr
  rw [mem_range] at hr
  rw [ite_eq_right (by omega)]

theorem potential_path (i j : Fin n) (hj : J < j.val) (h : i.val+1 = j.val) :
    potential K d J i - potential K d J j = (root K i j)^(d j.val) := by
  unfold potential
  rw [min_eq_right (show J ≤ i.val by omega),min_eq_right hj.le,← h,
    sum_range_succ,ite_eq_left (by omega),h,at_vertex,at_vertex,root]
  abel

variable {d J} {t : ℕ}

def realize_column (hd : Shape n d) (ht : t ≤ d J) :
    (partialColumn n d J t).Realization K where
  E := support d J t
  good := support_interval hd ht
  value := potential K d J
  zero := missing
  used := by
    intro i j hij
    obtain ⟨h,he⟩ := hij
    by_cases e : j.val ≤ J
    · rw [ite_eq_left e] at he
      rw [potential_front K d J i (by omega), potential_front K d J j e,
          partialColumn,ite_eq_left e,ite_eq_left (And.intro h he),pow_one,root]
      abel
    · rw [ite_eq_right e] at he
      rw [partialColumn,ite_eq_right e,ite_eq_left he]
      exact potential_path K d J i j (lt_of_not_ge e) he

end Board

end ModularDefect

end
end CommutingLifts
