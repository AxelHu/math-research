module
public import CommutingLifts.CommonGraphsLimits

/-!
# All numerical inputs for the local and global constraints
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Block
open Net
variable {n a t k d : ℕ}

theorem no_constant (hk : k+1 ≤ n) :
    (profile (complete n) (k+1) (one n)).coeff 0 = 0 := by
  rw [main,constant hk,constant (by omega),sub_self]

theorem triple {U : Finset (Fin n)} (hu : U.card = 3) (hk : k+1 ≤ 3) :
    (profile (complete n) (k+1) (keep U)).coeff 3 = 0 := by
  have h (m : ℕ) (hm : m ≤ 3) : padded 3 (n-3) m 3 = 0 := by
    apply padded_upper
    intro i hi
    rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega with rfl|rfl|rfl|rfl <;> decide
  rw [coeff,hu,h _ hk,h _ (by omega),sub_self]

theorem low_two (hn : 4 ≤ n) :
    (profile (complete n) 2 (one n)).coeff 2 = 1 := by
  rw [main n 1,line (by omega),line (a:=n) (by omega)]
  decide +kernel

theorem low_three (hn : 7 ≤ n) :
    (profile (complete n) 3 (one n)).coeff 3 = 1 ∧
    (profile (complete n) 3 (one n)).coeff 4 = 1 := by
  constructor <;> rw [main n 2,line (by omega),line (a:=n) (by omega)] <;> decide +kernel

theorem eight (hn : 10 ≤ n) : (profile (complete n) 3 (one n)).coeff 8 ≤ 5 := by
  rw [main n 2,line (a:=n) (k:=2) (by omega)]
  rcases eq_or_lt_of_le hn with rfl|e
  · decide +kernel
  rw [line (by omega)]
  decide +kernel

theorem singly {U : Finset (Fin n)} (hu : U.card+1=n) (hn : 7 ≤ n) :
    (profile (complete n) 3 (keep U)).coeff 2 = 1 ∧
    (profile (complete n) 3 (keep U)).coeff 3 = 2 := by
  have e (d : ℕ) : (profile (complete n) 3 (keep U)).coeff d =
      (gauss U.card 3 d : ℤ) - gauss U.card 1 d := by
    rw [coeff U 2,show n-U.card=1 by omega]
    simp only [padded,Nat.cast_add]
    ring
  constructor <;> rw [e,line (by omega),line (a:=U.card) (by omega)] <;> decide +kernel

theorem covers {U : Finset (Fin n)} (hu : U.card+3=n) (hn : 6 ≤ n) :
    (profile (complete n) 3 (keep U)).coeff 0 = 1 := by
  rw [coeff U 2,show n-U.card=3 by omega]
  have c (i : ℕ) (h : i ≤ 3) : gauss U.card i 0 = 1 := constant (by omega)
  simp only [padded,c 3 (by decide),c 2 (by decide),c 1 (by decide),c 0 (by decide)]
  decide +kernel

theorem full_block {U : Finset (Fin n)} {j : ℕ} (hu : U.card=j+3) (hj : 3 ≤ j) :
    (profile (complete n) 3 (keep U)).coeff (3*j) = 1 := by
  obtain ⟨h3,h2⟩ := third_top hj (n-(j+3))
  rw [coeff U 2,hu,h3,h2]
  simp

theorem separated (n k : ℕ) :
    slice (complete n) (discrete n) k = (n.choose k : ℤ[X]) := by
  rw [Cuts.all]
  simp [discrete_score,Cuts.graph,Cuts.level,card_powersetCard]

theorem total (n k : ℕ) :
    (profile (complete n) (k+1) (discrete n)).coeff 0 =
      (n.choose (k+1) : ℤ) - n.choose k := by
  rw [profile,ite_eq_right (Nat.succ_ne_zero k),Nat.add_sub_cancel,separated,separated,
    coeff_sub]
  simp

end Block

end CommonGraphs

end
end CommutingLifts
