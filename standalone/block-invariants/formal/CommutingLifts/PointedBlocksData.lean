module
public import CommutingLifts.PointedBlocksClearing

/-!
# From individual character terms to a short numerator and its value at one
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Series

open Polynomial

variable {K : Type*} [Field K]

/-- A series whose denominator divides the indicated power of the period polynomial,
including the value of the cleared numerator at one. -/
def Model (m r : ℕ) (s : PowerSeries K) (b : K) : Prop :=
  ∃ A : K[X], A.natDegree < (r + 1) * m ∧ eval 1 A = b ∧
    ↑A = (↑(period m : K[X]) : PowerSeries K) ^ (r + 1) * s

theorem Model.add {m r : ℕ} {s t : PowerSeries K} {a b : K}
    (hs : Model m r s a) (ht : Model m r t b) : Model m r (s + t) (a + b) := by
  obtain ⟨A, hA, ha, hs⟩ := hs
  obtain ⟨B, hB, hb, ht⟩ := ht
  refine ⟨A + B, lt_of_le_of_lt (natDegree_add_le A B) (max_lt hA hB), ?_, ?_⟩
  · rw [eval_add, ha, hb]
  · rw [Polynomial.coe_add, hs, ht, mul_add]

theorem Model.zero {m r : ℕ} (hm : 0 < m) : Model m r (0 : PowerSeries K) 0 := by
  refine ⟨0, ?_, eval_zero, ?_⟩
  · rw [natDegree_zero]
    exact Nat.mul_pos (Nat.succ_pos _) hm
  · rw [mul_zero, Polynomial.coe_zero]

theorem Model.sum {I : Type*} {m r : ℕ} (hm : 0 < m)
    (v : I → PowerSeries K) (b : I → K) (h : ∀ i, Model m r (v i) (b i)) (s : Finset I) :
    Model m r (∑ i ∈ s, v i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Model.zero (K := K) (r := r) hm
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (h i).add ih

theorem complete {m r : ℕ} {l : List K} (hr : l.length + 1 ≤ r) (hl : roots m l) :
    den l * (fill m (1 :: 1 :: l) * period m ^ (r - (l.length + 1))) =
      period m ^ (r + 1) := by
  have h : roots m (1 :: 1 :: l) := by simp [roots]; exact hl
  have he : (1 :: 1 :: l).length + (r - (l.length + 1)) = r + 1 := by simp; omega
  rw [den, ← mul_assoc, fill_cancel h, ← pow_add, he]

theorem single {m r : ℕ} (hm : 0 < m) {l : List K} (hr : l.length + 1 ≤ r)
    (hl : roots m l) {w : K} {s : PowerSeries K}
    (eq : ↑(den l) * s = ↑(C w * (exterior l).1)) :
    Model m r s (if l.length + 1 = r ∧ allOne l then
      (2 : K) ^ (r - 2) * (m : K) ^ (r + 1) * w else 0) := by
  refine ⟨C w * num m r l, ?_, ?_, ?_⟩
  · refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    exact bound hm hr
  · rw [eval_mul, eval_C, value hr hl, mul_comm]
    split <;> simp
  · let q := fill m (1 :: 1 :: l) * period m ^ (r - (l.length + 1))
    have en : C w * num m r l = C w * (exterior l).1 * q := by
      unfold q num
      ring
    rw [en, Polynomial.coe_mul, ← eq, ← Polynomial.coe_pow, ← complete hr hl]
    rw [Polynomial.coe_mul (den l) q]
    change _ * (q : PowerSeries K) = (↑(den l) * (q : PowerSeries K)) * s
    ring

def topMass {I : Type*} [Fintype I] (l : I → List K) (w : I → K) (r : ℕ) :=
  ∑ i, if (l i).length + 1 = r ∧ allOne (l i) then w i else 0

theorem aggregate {I : Type*} [Fintype I] {m r : ℕ} (hm : 0 < m)
    (l : I → List K) (w : I → K) (v : I → PowerSeries K)
    (hr : ∀ i, (l i).length + 1 ≤ r) (hl : ∀ i, roots m (l i))
    (eq : ∀ i, ↑(den (l i)) * v i = ↑(C (w i) * (exterior (l i)).1)) :
    Model m r (∑ i, v i)
      ((2 : K) ^ (r - 2) * (m : K) ^ (r + 1) * topMass l w r) := by
  rw [topMass, mul_sum]
  refine Model.sum hm _ _ (fun i => ?_) univ
  rw [mul_ite, mul_zero]
  exact single hm (hr i) (hl i) (eq i)

end Series

end PointedBlocks

end
end CommutingLifts
