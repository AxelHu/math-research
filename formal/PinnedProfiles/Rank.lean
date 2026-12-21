import PinnedProfiles.Window

/-! Usable rank on the inspected depths. A failed radial test pays the full ambient cost. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


def usable (p : ℕ → ℝ) (bad : ℕ → Prop) (i : ℕ) :=
  if bad i then (0:ℝ) else 1 + p i

def savings (n D₀ c m : ℕ) (p : ℕ → ℝ) (bad : ℕ → Prop)
    (j o h : ℕ) := usable p bad (angle n D₀ c m (j,o,h))

variable {n D₀ c m J : ℕ}

theorem usable_lower {p : ℕ → ℝ} {bad : ℕ → Prop} {d v e : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i < n, 1 + p i ≤ d) (hv : v * n ≤ ∑ i ∈ range n, p i)
    (he : count (range n) bad ≤ e) :
    (1+v)*n - d*e ≤ ∑ i ∈ range n, usable p bad i := by
  have hs (i) (hi : i ∈ range n) :
      1 + p i ≤ usable p bad i + d * mark (bad i) := by
    by_cases h : bad i
    · simpa [usable,mark,h] using hp i (mem_range.mp hi)
    · simp [usable,mark,h]
  have ht := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_one, ← mul_sum] at ht
  unfold count at he
  linarith [mul_le_mul_of_nonneg_left he hd]

namespace Window

variable (W : Window n D₀ c m J)
include W

theorem credit_sum (p : ℕ → ℝ) (bad : ℕ → Prop) :
    (∑ j ∈ range J, credit c m (savings n D₀ c m p bad j)) =
      ∑ i ∈ depths n D₀ c m J, usable p bad i := by
  rw [depths,sum_image W.angle_injective]
  simp only [indices,sum_product,credit,savings]

theorem credit_lower {p : ℕ → ℝ} {bad : ℕ → Prop} {d v e : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i < n, 1 + p i ≤ d) (hv : v * n ≤ ∑ i ∈ range n, p i)
    (he : count (range n) bad ≤ e) :
    (1+v)*n - d*((D₀:ℝ) + 5*m*J + width c m + e) ≤
      ∑ j ∈ range J, credit c m (savings n D₀ c m p bad j) := by
  rw [W.credit_sum]
  let F := (range n) \ depths n D₀ c m J
  have hF : (F.card : ℝ) ≤ D₀ + 5*(m:ℝ)*J + width c m := by
    exact_mod_cast W.omitted
  have hu (i) (hi : i ∈ F) : usable p bad i ≤ d := by
    by_cases h : bad i
    · simpa [usable,h] using hd
    · simpa [usable,h] using hp i (mem_range.mp (mem_sdiff.mp hi).1)
  have hs := sum_le_sum hu
  rw [sum_const,nsmul_eq_mul] at hs
  have ht := usable_lower hd hp hv he
  rw [← sum_sdiff W.subset] at ht
  change _ ≤ (∑ i ∈ F, usable p bad i) + _ at ht
  linarith only [ht,hs,mul_le_mul_of_nonneg_right hF hd]

theorem savings_upper {p : ℕ → ℝ} {bad : ℕ → Prop} {d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ i < n, 1 + p i ≤ d) {j : ℕ} (hj : j < J) :
    ∀ o < c, ∀ t < m, savings n D₀ c m p bad j o t ≤ d := by
  intro o ho t ht
  have hi := W.angle_lt (v := (j,o,t)) (by simp [indices,hj,ho,ht])
  unfold savings usable
  split
  · exact hd
  · exact hp _ hi

end Window

end PinnedProfiles
