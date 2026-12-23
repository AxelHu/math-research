import CutOverlaps.PacketGainProbeAll

/-! Uniform constants for arbitrary candidate counts.
A false acceptance of order 1/M³ per proposal and an exceptional
probability of 1/M cost at most six bits in total. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}


def allowance (n : ℝ) := 1/(4*n^2)

variable {n : ℝ}

theorem allowance_pos (large : 1 ≤ n) : 0 < allowance n := by
  unfold allowance
  positivity

theorem allowance_le (large : 1 ≤ n) : allowance n ≤ 1/4 := by
  unfold allowance
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [large])

theorem log_size (large : 1 ≤ n) : bits (1/n) ≤ 2*n := by
  have h := zero_lt_one.trans_le large
  rw [bits,one_div,Real.log_inv,neg_neg]
  exact (div_le_iff₀ log_two_pos).mpr (by linarith only [Real.log_le_sub_one_of_pos h, mul_le_mul_of_nonneg_left half_le_log h.le])

theorem allowance_price (large : 1 ≤ n) : n * overhead (allowance n) ≤ 3 := by
  have h := zero_lt_one.trans_le large
  have eq : bits (allowance n) = 2 + 2 * bits (1/n) := by
    rw [allowance,bits,bits,one_div,one_div,Real.log_inv,Real.log_inv,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,
      show (4:ℝ) = 2 * 2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    have p := log_two_pos
    push_cast
    field_simp
    ring
  unfold overhead
  rw [eq,allowance]
  have hi : 2 + 2 * bits (1/n) + 5 ≤ 12 * n := by linarith only [log_size large,large]
  field_simp
  linarith only [hi]

theorem small_parameter (positive : 0 < ε) (at_most : ε ≤ 1) :
    ∃ β : ℝ, ∀ n : ℝ, 1 ≤ n → Small β (allowance n) ε := by
  let m := 3/ε
  have large : 1 ≤ m := (le_div_iff₀ positive).mpr (by linarith only [at_most])
  have bill : overhead (allowance m) ≤ ε := by
    have eq : m * ε = 3 := div_mul_cancel₀ _ positive.ne'
    exact le_of_mul_le_mul_left ((allowance_price large).trans_eq eq.symm) (by positivity)
  exact ⟨allowance m,fun _ hn => ⟨allowance_pos large,
    (allowance_le large).trans (by norm_num),allowance_pos hn,allowance_le hn,bill,at_most⟩⟩

omit [IsFiniteMeasure μ] in
theorem uniform_price (large : 1 ≤ n) (bad : μ.real E ≤ 1/n) :
    1 + n * overhead (allowance n) + μ.real E * bits (1/n) ≤ 6 := by
  have h := zero_lt_one.trans_le large
  have low := (mul_le_mul_of_nonneg_left (log_size large)
    (show 0 ≤ μ.real E from measureReal_nonneg)).trans
    (mul_le_mul_of_nonneg_right bad (by positivity))
  rw [show 1/n*(2*n) = 2 by field_simp] at low
  linarith only [allowance_price large,low]

variable {I : Type*} [Fintype I] [Nonempty I] {code : Ω → I} {W Y H B : Cells Ω}

omit [IsFiniteMeasure μ] in
theorem uniform_test (s : ∀ n : ℝ, 1 ≤ n → Small β (allowance n) ε)
    (read : Y.refines H) (flag : B.parts.card ≤ 2)
    (mE : MeasurableSet E) (bad : μ.real E ≤ 1/(Fintype.card I:ℝ))
    (charts : Charts μ (W.pair H) V (Y.pair B) (F.pair H) E code ℝ β
      (allowance (Fintype.card I))) :
    Observes μ W V Y F code ε 6 := by
  have n : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  exact ⟨β,_,s _ n,H,B,E,read,flag,mE,uniform_price n bad,charts⟩

end DistinctPressure.PacketGain.Probe
