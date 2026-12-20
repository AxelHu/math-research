import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Choosing a prime mask by weighted averaging

The rows are prime powers of a common order n. A column is a prime of the
grid denominator. The column capacity is log ord_p(g), and a row spends
its entire weight on each included column. Columns of zero capacity need
no division and may lie outside every row.
-/

namespace FibreEntropy
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  {s : ι → Finset κ} {w t : ι → ℝ} {z c : κ → ℝ}

theorem mask_budget (hw : ∀ i, 0 < w i) (hz : ∀ j, 0 ≤ z j)
    (hcost : ∀ j, ∑ i, (if j ∈ s i then w i else 0) ≤ c j)
    (hcap : ∀ i, ∀ j ∈ s i, c j ≤ t i) :
    ∑ i, w i * ((∑ j ∈ s i, z j) / t i) ≤ ∑ j, z j := by
  classical
  let a := fun i j => if j ∈ s i then w i else 0
  have he : ∀ i, w i * ((∑ j ∈ s i, z j) / t i) = ∑ j, a i j * (z j / t i) := by
    intro i
    simp_rw [div_eq_mul_inv]
    rw [Finset.sum_mul, Finset.mul_sum]
    unfold a
    simp only [ite_mul, zero_mul, ← Finset.sum_filter]
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  have ha : ∀ i, 0 ≤ a i j := by
    intro i
    unfold a
    split
    · exact (hw _).le
    · exact le_rfl
  by_cases hp : 0 < c j
  · calc
      _ ≤ ∑ i, a i j * (z j / c j) := by
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : j ∈ s i
        · exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (hz j) hp (hcap i j hi)) (ha i)
        · simp [a,hi]
      _ ≤ c j * (z j / c j) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (hcost j) (div_nonneg (hz j) hp.le)
      _ = z j := mul_div_cancel₀ _ hp.ne'
  · have h₀ : ∀ i, a i j = 0 := by
      intro i
      have hi : a i j ≤ c j :=
        (Finset.single_le_sum (fun k _ => ha k) (Finset.mem_univ i)).trans (hcost j)
      exact le_antisymm (hi.trans (le_of_not_gt hp)) (ha i)
    simpa [h₀] using hz j

theorem choose_mask [Nonempty ι]
    (hw : ∀ i, 0 < w i) (ht : ∀ i, 0 < t i) (hz : ∀ j, 0 ≤ z j)
    (hcost : ∀ j, ∑ i, (if j ∈ s i then w i else 0) ≤ c j)
    (hcap : ∀ i, ∀ j ∈ s i, c j ≤ t i) :
    ∃ i, 0 < t i ∧ (∑ j ∈ s i, z j) / t i ≤ (∑ j, z j) / ∑ i, w i := by
  classical
  let r := fun i => (∑ j ∈ s i, z j) / t i
  obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image r Finset.univ_nonempty
  refine ⟨i, ht i, (le_div_iff₀ (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty)).mpr ?_⟩
  rw [mul_comm, Finset.sum_mul]
  refine le_trans ?_ (mask_budget hw hz hcost hcap)
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hmin j hj) (hw j).le

end
end FibreEntropy
