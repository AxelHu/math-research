module
public import CommutingLifts.WheelBoundTaylor

/-!
# Testing separate pole orders with disjoint chains and recovering all bounds from their sum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace WheelBound

open Finset
open scoped Classical

namespace Poles

variable {K : Type*} [CommRing K] [IsDomain K] {r n : ℕ}

/-- Full blocks ending before the distinguished last position. -/
def vertex (hr : 0 < r) (a : Fin (n/r)) (j : Fin r) : Fin n :=
  ⟨a.val*r + j.val, by
    have h : (a.val+1) * r ≤ n :=
      (Nat.le_div_iff_mul_le hr).mp (Nat.succ_le_of_lt a.isLt)
    rw [Nat.add_mul, one_mul] at h
    omega⟩

theorem ordered (hr : 0 < r) (a : Fin (n/r)) :
    StrictMono (vertex hr a) := by
  intro j k hj
  change a.val*r + j.val < a.val*r + k.val
  exact Nat.add_lt_add_left hj _

theorem block (hr : 0 < r) (a : Fin (n/r)) (j : Fin r) :
    (vertex hr a j).val / r = a.val := by
  apply Nat.div_eq_of_lt_le
  · change a.val*r ≤ a.val*r + j.val
    omega
  · change a.val*r + j.val < (a.val+1)*r
    rw [Nat.add_mul, one_mul]
    omega

theorem distinct (hr : 0 < r) {a b : Fin (n/r)} (h : a ≠ b) (i j : Fin r) :
    vertex hr a i ≠ vertex hr b j := by
  intro hh
  apply h
  apply Fin.ext
  rw [← block hr a i, hh, block]

theorem lower (f : Polynomial K) (b : Fin (n/r) → K) (hb : Function.Injective b)
    (h0 : f.eval 0 ≠ 0) (hz : ∀ j, f.eval (b j) = 0) :
    n / r ≤ f.natDegree := by
  by_contra! hl
  have hu : f = 0 := f.eq_zero_of_natDegree_lt_card_of_eval_eq_zero hb hz (by simpa)
  exact h0 (by rw [hu, Polynomial.eval_zero])

theorem sharp (d : ℕ → ℕ)
    (h : ∀ j < n, j/r ≤ d j) (ht : ∑ j ∈ range n, d j ≤ Load.cost r n) :
    ∀ j < n, d j = j/r := by
  unfold Load.cost at ht
  have hb : ∀ j ∈ range n, j/r ≤ d j := fun j hj => h j (mem_range.mp hj)
  have hsum := le_antisymm (sum_le_sum hb) ht
  exact fun j hj => ((sum_eq_sum_iff_of_le hb).mp hsum j (mem_range.mpr hj)).symm

/-- After the lower bound the pole budget implies uniqueness.
The divisibility hypothesis is the deletion of the first coordinate. -/
theorem rigid [CharZero K] (hr : 0 < r)
    (f g : MvPolynomial (Fin n) K) (i : Fin n)
    (hf : Grid.Wheel r f) (hg : Grid.Wheel r g) (hv : MvPolynomial.X i ∣ f - g)
    (d : ℕ → ℕ) (h : ∀ j < n, j/r ≤ d j)
    (ht : ∑ j ∈ range n, d j ≤ Load.cost r n)
    (had : (∀ j < n, d j = j/r) → f.totalDegree ≤ Load.cost r n)
    (hgd : g.totalDegree ≤ Load.cost r n) :
    f = g := by
  apply Grid.Wheel.determine hr hf hg i hv
  rw [Fintype.card_fin]
  exact (MvPolynomial.totalDegree_sub f g).trans (max_le (had (sharp d h ht)) hgd)

end Poles

end WheelBound

end
end CommutingLifts
