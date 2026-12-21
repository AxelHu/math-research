import CutOverlaps.PastJoint

/-! Compare the conditional entropy with the unconditional
lower surprise. An exceptional posterior need not have bounded
information: only its probability is charged. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Cells Finset

variable {Ω : Type*} (G : MeasurableSpace Ω) [M : MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (C : Cells Ω)

def stale (b : ℝ) (U : Set Ω) := { _x : Ω | bits (μ.real U) < b }

omit [IsProbabilityMeasure μ] in
theorem stale_known (b : ℝ) (U : Set Ω) : MeasurableSet[G] (stale μ b U) := by
  unfold stale
  by_cases h : bits (μ.real U) < b <;> simp [h]

variable {G} {D b a : ℝ}

theorem recover (sub : G ≤ M) (d : 0 < D) (nn : 0 ≤ a) (slack : b ≤ a) :
    ∀ᵐ x ∂μ, b - |bits D| ≤ entropyAt G μ C x +
      a * (share G μ C (alarm G μ C D) x + share G μ C (stale μ b) x) := by
  filter_upwards [regular_ae μ C sub] with x hx
  unfold entropyAt share
  conv_lhs => rw [← one_mul (b - _),← hx.2,sum_mul]
  rw [←sum_add_distrib,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun U hU => ?_
  let q := posterior G μ U x
  obtain ⟨lo,hi⟩ := hx.1 U hU
  have positive : 0 ≤ term G μ U x := mul_nonneg lo (bits_nonneg lo hi)
  have small : q * (b - |bits D|) ≤ a * q := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((sub_le_self _ (abs_nonneg _)).trans slack) lo
  by_cases S : x ∈ stale μ b U
  · rw [Set.indicator_of_mem S]
    refine small.trans (le_add_of_nonneg_of_le positive (mul_le_mul_of_nonneg_left ?_ nn))
    exact le_add_of_nonneg_left (by
      by_cases h : x ∈ alarm G μ C D U
      · rwa [Set.indicator_of_mem h]
      rw [Set.indicator_of_notMem h])
  rw [Set.indicator_of_notMem S,add_zero]
  by_cases P : x ∈ alarm G μ C D U
  · rw [Set.indicator_of_mem P]
    exact small.trans (le_add_of_nonneg_of_le positive le_rfl)
  rw [Set.indicator_of_notMem P,mul_zero,add_zero,term]
  rcases lo.eq_or_lt with z|pos
  · rw [←z,zero_mul,zero_mul]
  apply mul_le_mul_of_nonneg_left _ lo
  have bound := alarm_off G μ C D hx P
  have mass : 0 < μ.real U := pos_of_mul_pos_right (pos.trans_le bound) d.le
  have i : b ≤ bits (μ.real U) := not_lt.mp S
  refine le_trans ?_ (bit_order pos bound)
  have eq : bits (D * μ.real U) = bits D + bits (μ.real U) := by
    unfold bits
    rw [Real.log_mul d.ne' mass.ne']
    ring
  linarith only [i,eq,neg_le_abs (bits D)]

end CutOverlaps.Dictionary.Past
