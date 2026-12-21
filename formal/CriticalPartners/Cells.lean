import CriticalPartners.Product
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two complementary selections of descendants. The same exponential
estimate discards the heavy cells in a positive window and the light cells
on a negative full prefix. -/

noncomputable section

namespace CriticalPartners

open Finset Real

variable {ι : Type*} [Fintype ι] {p : ι → ℝ}

def heavy [DecidableEq ι] (p : ι → ℝ) (r : ℝ) : Finset (ι → Bool) :=
  {x | information p x ≤ r}

def light [DecidableEq ι] (p : ι → ℝ) (r : ℝ) : Finset (ι → Bool) :=
  {x | r < information p x}

theorem light_mass {r : ℝ} (hp : ∀ i, FairRange (p i))
    {x : ι → Bool} (hx : r ≤ information p x) :
    mass p x ≤ (2 : ℝ) ^ (-r) := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  rw [← log_le_log_iff (mass_pos hp x) (rpow_pos_of_pos htwo _), log_rpow htwo]
  rw [information, le_div_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))] at hx
  linarith

theorem heavy_mass {r : ℝ} (hp : ∀ i, FairRange (p i))
    {x : ι → Bool} (hx : information p x ≤ r) :
    1 ≤ (2 : ℝ) ^ r * mass p x := by
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hpos := rpow_pos_of_pos htwo r
  rw [← log_le_log_iff zero_lt_one (mul_pos hpos (mass_pos hp x)), log_one,
    log_mul hpos.ne' (mass_pos hp x).ne', log_rpow htwo]
  rw [information, div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))] at hx
  linarith

variable [DecidableEq ι]

theorem heavy_count (hp : ∀ i, FairRange (p i)) (r : ℝ) :
    ((heavy p r).card : ℝ) ≤ (2 : ℝ) ^ r := by
  calc
    _ = ∑ _x ∈ heavy p r, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ heavy p r, (2 : ℝ) ^ r * mass p x := by
      exact sum_le_sum (fun _ hx => heavy_mass hp (mem_filter.mp hx).2)
    _ ≤ ∑ x, (2 : ℝ) ^ r * mass p x :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ =>
        mul_nonneg (by positivity) (mass_pos hp x).le)
    _ = _ := by rw [← mul_sum, mass_total, mul_one]

theorem split_total (p : ι → ℝ) (r : ℝ) :
    ∑ x ∈ heavy p r, mass p x + ∑ x ∈ light p r, mass p x = 1 := by
  unfold heavy light
  simp_rw [← not_le]
  rw [sum_filter_add_sum_filter_not, mass_total]

/-- In the singularity direction most mass fits into few heavy cells. -/
theorem heavy_cover (hp : ∀ i, FairRange (p i)) {A a r : ℝ}
    (hA : 0 < A) (hcard : (Fintype.card ι : ℝ) ≤ A)
    (ha : 0 < a) (ha' : a ≤ 2 * A) (hgap : meanBits p + a ≤ r) :
    ((heavy p r).card : ℝ) ≤ (2 : ℝ) ^ r ∧
    1 - exp (-(a ^ 2) / (16 * A)) ≤ ∑ x ∈ heavy p r, mass p x := by
  have h := one_sided hp (light p r) (s := 1) (by norm_num) hA hcard ha ha'
    (fun x hx => by
      have hh : r < information p x := (mem_filter.mp hx).2
      linarith)
  exact ⟨heavy_count hp r, by linarith only [h, split_total p r]⟩

/-- Submasses need not remain independent after restricting to a patch. -/
theorem removed_weight (hp : ∀ i, FairRange (p i)) {A a r m : ℝ}
    (hA : 0 < A) (hcard : (Fintype.card ι : ℝ) ≤ A)
    (ha : 0 < a) (ha' : a ≤ 2 * A) (hgap : r + a ≤ meanBits p)
    (hm : 0 ≤ m) {η : (ι → Bool) → ℝ} (hη : ∀ x, η x ≤ m * mass p x) :
    ∑ x ∈ heavy p r, η x ≤ m * exp (-(a ^ 2) / (16 * A)) := by
  have h := one_sided hp (heavy p r) (s := -1) (by norm_num) hA hcard ha ha'
    (fun x hx => by
      have hh : information p x ≤ r := (mem_filter.mp hx).2
      linarith)
  apply (sum_le_sum (s := heavy p r) (fun i _ => hη i)).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h hm

theorem retained_weight (hp : ∀ i, FairRange (p i)) {m r B : ℝ}
    (hm : 0 ≤ m) {η : (ι → Bool) → ℝ} (hη : ∀ x, η x ≤ m * mass p x)
    (S : Finset (ι → Bool)) (hS : S ⊆ light p r) (hB : (S.card : ℝ) ≤ B) :
    ∑ x ∈ S, η x ≤ B * (m * (2 : ℝ) ^ (-r)) := by
  calc
    _ ≤ ∑ _x ∈ S, m * (2 : ℝ) ^ (-r) := by
      refine sum_le_sum (fun x hx => (hη x).trans (mul_le_mul_of_nonneg_left ?_ hm))
      have h : r < information p x := (mem_filter.mp (hS hx)).2
      exact light_mass hp h.le
    _ = (S.card : ℝ) * (m * (2 : ℝ) ^ (-r)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by positivity)

end CriticalPartners
