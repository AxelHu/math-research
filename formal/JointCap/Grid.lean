import JointCap.Clique
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Charges from the actual masses of the occupied cells.
The label type need not be finite or carry a chosen equality test. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {Q : V →L[ℝ] Y} {R n J v T : ℝ} {k : a.I → B}

def gridCells (a : Family V) (k : a.I → B) (s : Finset a.I) : Finset B :=
  s.image k

def gridMass (a : Family V) (k : a.I → B) (b : B) : ℝ :=
  ∑ i with k i = b, a.p i

def gridCharge (a : Family V) (k : a.I → B) (J : ℝ) (i : a.I) : ℝ :=
  a.p i / (J * gridMass a k (k i))

def gridEntropy (a : Family V) (k : a.I → B) : ℝ :=
  -∑ i, a.p i * log (gridMass a k (k i))

/-- The bound counts distinct labels on a clique, allowing repeated centers. -/
def GridBound (a : Family V) (Q : V →L[ℝ] Y) (R n : ℝ) (k : a.I → B) (J : ℝ) : Prop :=
  ∀ s : Finset a.I, (∀ i ∈ s, ∀ j ∈ s, Adj a Q R n i j) →
    ((gridCells a k s).card : ℝ) ≤ J

theorem grid_partition (a : Family V) (k : a.I → B) (s : Finset a.I) (f : a.I → ℝ) :
    ∑ b ∈ gridCells a k s, ∑ i ∈ s with k i = b, f i = ∑ i ∈ s, f i :=
  Finset.sum_fiberwise_of_maps_to (g := k) (fun _ hi => Finset.mem_image_of_mem k hi) f

theorem grid_integral (a : Family V) (k : a.I → B) (f : B → ℝ) :
    ∑ i, a.p i * f (k i) = ∑ b ∈ gridCells a k Finset.univ, gridMass a k b * f b := by
  rw [← grid_partition a k Finset.univ (fun i => a.p i * f (k i))]
  apply Finset.sum_congr rfl
  intro b _
  rw [gridMass, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(Finset.mem_filter.mp hi).2]

theorem gridMass_total (k : a.I → B) (htotal : ∑ i, a.p i = 1) :
    ∑ b ∈ gridCells a k Finset.univ, gridMass a k b = 1 :=
  (grid_partition a k Finset.univ a.p).trans htotal

theorem gridEntropy_eq (a : Family V) (k : a.I → B) :
    gridEntropy a k =
      -∑ b ∈ gridCells a k Finset.univ, gridMass a k b * log (gridMass a k b) :=
  congrArg Neg.neg (grid_integral a k (fun b => log (gridMass a k b)))

theorem gridMass_pos (k : a.I → B) (hp : ∀ i, 0 < a.p i) (i : a.I) :
    0 < gridMass a k (k i) :=
  Finset.sum_pos (fun j _ => hp j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

theorem gridMass_pos_of_mem (hp : ∀ i, 0 < a.p i) {s : Finset a.I} {b : B}
    (hb : b ∈ gridCells a k s) : 0 < gridMass a k b := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
  exact gridMass_pos k hp i

theorem gridCharge_pos (k : a.I → B) (hp : ∀ i, 0 < a.p i) (hJ : 0 < J) (i : a.I) :
    0 < gridCharge a k J i :=
  div_pos (hp i) (mul_pos hJ (gridMass_pos k hp i))

/-- Each occupied cell receives exactly one share, irrespective of its mass. -/
theorem gridCharge_cell (hp : ∀ i, 0 < a.p i) {s : Finset a.I} {b : B}
    (hb : b ∈ gridCells a k s) (J : ℝ) :
    ∑ i with k i = b, gridCharge a k J i = 1 / J := by
  calc
    _ = gridMass a k b / (J * gridMass a k b) := by
      rw [div_eq_mul_inv, gridMass, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [gridCharge, (Finset.mem_filter.mp hi).2, div_eq_mul_inv]
      rfl
    _ = 1 / J := by
      rw [mul_comm J, div_mul_eq_div_div, div_self (gridMass_pos_of_mem hp hb).ne']

theorem grid_admissible (hp : ∀ i, 0 < a.p i) (hJ : 0 < J)
    (hbound : GridBound a Q R n k J) : Admissible a Q R n (gridCharge a k J) where
  pos := gridCharge_pos k hp hJ
  bound := by
    intro s hs
    rw [← grid_partition a k s (gridCharge a k J)]
    apply (Finset.sum_le_card_nsmul _ _ (1 / J) ?_).trans
    · rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
      exact (div_le_one hJ).mpr (hbound s hs)
    · intro b hb
      rw [← gridCharge_cell hp hb J]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact Finset.filter_subset_filter _ (Finset.subset_univ s)
      · exact fun i _ _ => (gridCharge_pos k hp hJ i).le

theorem grid_log_ratio (k : a.I → B) (hp : ∀ i, 0 < a.p i) (hJ : 0 < J) (i : a.I) :
    log (a.p i / gridCharge a k J i) = log J + log (gridMass a k (k i)) := by
  rw [gridCharge, div_div_cancel₀ (hp i).ne', log_mul hJ.ne' (gridMass_pos k hp i).ne']

theorem grid_mean (k : a.I → B) (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hJ : 0 < J) (v : ℝ) :
    ∑ i, a.p i * (v * a.duration i + log (a.p i / gridCharge a k J i)) =
      v * (∑ i, a.p i * a.duration i) + log J - gridEntropy a k := by
  calc
    _ = ∑ i, (v * (a.p i * a.duration i) + a.p i * log J +
          a.p i * log (gridMass a k (k i))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [grid_log_ratio k hp hJ]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, htotal, one_mul, gridEntropy, sub_neg_eq_add]

theorem grid_mean_neg (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hJ : 0 < J) (htime : ∀ i, a.duration i ≤ T) (hv : 0 ≤ v)
    (hH : v * T + log J < gridEntropy a k) :
    ∑ i, a.p i * (v * a.duration i + log (a.p i / gridCharge a k J i)) < 0 := by
  rw [grid_mean k hp htotal hJ v, sub_neg]
  have ht : ∑ i, a.p i * a.duration i ≤ T := by
    calc
      _ ≤ ∑ i, a.p i * T := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (htime i) (hp i).le
      _ = T := by rw [← Finset.sum_mul, htotal, one_mul]
  exact lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left ht hv) _) hH

theorem grid_certificate (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hJ : 0 < J) (hbound : GridBound a Q R n k J) (htime : ∀ i, a.duration i ≤ T)
    (hv : 0 ≤ v) (hH : v * T + log J < gridEntropy a k) :
    Admissible a Q R n (gridCharge a k J) ∧
      ∑ i, a.p i * (v * a.duration i + log (a.p i / gridCharge a k J i)) < 0 :=
  ⟨grid_admissible hp hJ hbound, grid_mean_neg hp htotal hJ htime hv hH⟩

end JointCap
