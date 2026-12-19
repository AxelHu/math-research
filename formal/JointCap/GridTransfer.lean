import JointCap.GridOverlap

/-! All-order stability of the label entropies of a finite coupling.
The one-sided degree counts labels over a fixed label on the other side. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {V B C : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {a : Family V} {k : a.I → B} {l : a.I → C} {J q : ℝ}

def GridDegree (a : Family V) (k : a.I → B) (l : a.I → C) (J : ℝ) : Prop :=
  ∀ z, ((gridCells a k (Finset.univ.filter fun i => l i = z)).card : ℝ) ≤ J

theorem GridDegree.cap (h : GridDegree a k l J) (hp : ∀ i, 0 < a.p i)
    (hJ : 0 < J) (z : C) : ∑ i with l i = z, gridCharge a k J i ≤ 1 := by
  let s := Finset.univ.filter fun i => l i = z
  rw [← grid_partition a k s (gridCharge a k J)]
  apply (Finset.sum_le_card_nsmul _ _ (1 / J) ?_).trans
  · rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
    exact (div_le_one hJ).mpr (h z)
  · intro b hb
    rw [← gridCharge_cell hp hb J]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset_filter _ (Finset.subset_univ s)
    · exact fun i _ _ => (gridCharge_pos k hp hJ i).le

theorem pressure_zero_of_cell_cap {c : a.I → ℝ} (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1) (hc : ∀ i, 0 < c i)
    (hcap : ∀ z, ∑ i with l i = z, c i ≤ 1) (hq : 0 ≤ q) :
    -gridRenyi a l q ≤ blockPressure a c q 0 := by
  by_cases h : q = 1
  · simp only [gridRenyi, blockPressure, if_pos h, zero_mul, zero_add]
    rw [gridEntropy_eq, neg_neg, ← grid_partition a l Finset.univ (fun i =>
      a.p i * log (a.p i / c i))]
    apply Finset.sum_le_sum
    intro b hb
    have hh := gridMass_pos_of_mem hp hb
    exact grid_cell_lower hh (hcap b) zero_le_one
      (fun i => grid_log_tangent (hp i) (hc i) hh)
  · rw [gridRenyi, blockPressure, if_neg h, if_neg h, ← neg_sub q 1, div_neg, neg_neg]
    apply signed_log_div_le (gridPower_pos l hp htotal q) (blockMoment_pos hp htotal c q 0)
      (sub_ne_zero.mpr h)
    simp only [gridPower, blockMoment, zero_mul, zero_add]
    rw [← grid_partition a l Finset.univ (fun i => a.p i * exp ((q - 1) * log (a.p i / c i))),
      Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    have hh := gridMass_pos_of_mem hp hb
    rw [← grid_mass_power hh q, mul_left_comm (q - 1), Finset.mul_sum]
    exact grid_cell_lower hh (hcap b)
      (mul_nonneg (sq_nonneg (q - 1)) (exp_pos ((q - 1) * log (gridMass a l b))).le)
      (fun i => grid_power_tangent (hp i) (hc i) hh hq)

theorem GridDegree.renyi (h : GridDegree a k l J) (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1) (hJ : 0 < J) (hq : 0 ≤ q) :
    gridRenyi a k q ≤ gridRenyi a l q + log J := by
  have ht := pressure_zero_of_cell_cap hp htotal (gridCharge_pos k hp hJ) (h.cap hp hJ) hq
  rw [grid_pressure_zero k hp htotal hJ] at ht
  linarith only [ht]

theorem GridDegree.mass (h : GridDegree a k l J) (hp : ∀ i, 0 < a.p i)
    (hJ : 0 < J) {j : a.I} (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) (z : C) :
    gridMass a l z ≤ J * gridMass a k (k j) := by
  let A := J * gridMass a k (k j)
  have hA : 0 < A := mul_pos hJ (gridMass_pos k hp j)
  calc
    _ ≤ ∑ i with l i = z, A * gridCharge a k J i := by
      apply Finset.sum_le_sum
      intro i _
      have hd := mul_pos hJ (gridMass_pos k hp i)
      rw [gridCharge, ← mul_div_assoc, le_div_iff₀ hd, mul_comm (a.p i)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hj i) hJ.le) (hp i).le
    _ ≤ A := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hA.le (h.cap hp hJ z)

theorem GridDegree.peak (h : GridDegree a k l J) (hp : ∀ i, 0 < a.p i)
    (hJ : 0 < J) {j : a.I} (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j))
    (u : a.I) : -log (gridMass a k (k j)) ≤ -log (gridMass a l (l u)) + log J := by
  have hh := log_le_log (gridMass_pos l hp u) (h.mass hp hJ hj (l u))
  rw [log_mul hJ.ne' (gridMass_pos k hp j).ne'] at hh
  linarith only [hh]

theorem gridDegree_of_neighbors {N : C → Set B} {L : ℕ}
    (hN : ∀ z, (N z).Finite ∧ (N z).ncard ≤ L) (h : ∀ i, k i ∈ N (l i)) :
    GridDegree a k l (L : ℝ) := by
  intro z
  apply Nat.cast_le.mpr
  rw [← Set.ncard_coe_finset, gridCells_coe]
  obtain ⟨hf, hn⟩ := hN z
  refine le_trans (Set.ncard_le_ncard ?_ hf) hn
  rintro _ ⟨i, hi, rfl⟩
  rw [← (Finset.mem_filter.mp hi).2]
  exact h i

variable {ι : Type*} [Fintype ι] {c D : ℝ} {u w : a.I → ι → ℤ}

theorem cubeDegree (h : ∀ i, u i ∈ cubeNeighbors c D (w i)) :
    GridDegree a u w (cubeNeighborCount (Fintype.card ι) c D) :=
  gridDegree_of_neighbors (cubeNeighbors_card c D) h

theorem cubeCoupling_entropy (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (h : ∀ i, u i ∈ cubeNeighbors c D (w i)) :
    let J : ℝ := cubeNeighborCount (Fintype.card ι) c D
    (∀ q : ℝ, 0 ≤ q → |gridRenyi a u q - gridRenyi a w q| ≤ log J) ∧
    (∀ j t, (∀ i, gridMass a u (u i) ≤ gridMass a u (u j)) →
      (∀ i, gridMass a w (w i) ≤ gridMass a w (w t)) →
        |log (gridMass a u (u j)) - log (gridMass a w (w t))| ≤ log J) := by
  have h₁ := cubeDegree (a := a) h
  have h₂ := cubeDegree (a := a) (fun i => cubeNeighbors_symm (h i))
  have hJ : 0 < (cubeNeighborCount (Fintype.card ι) c D : ℝ) :=
    Nat.cast_pos.mpr (pow_pos (Nat.succ_pos _) _)
  constructor
  · intro q hq
    have hl := h₁.renyi hp htotal hJ hq
    have hr := h₂.renyi hp htotal hJ hq
    rw [abs_le]
    constructor <;> linarith only [hl, hr]
  · intro j t hj ht
    have hl := h₁.peak hp hJ hj t
    have hr := h₂.peak hp hJ ht j
    rw [abs_le]
    constructor <;> linarith only [hl, hr]

end JointCap
