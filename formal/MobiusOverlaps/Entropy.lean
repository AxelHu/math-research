import MobiusOverlaps.Counts

/-! Uniform probability on the original spellings. Entropy is summed
over distinct maps with their actual grouped masses, in bits. -/

noncomputable section
open Set Real Filter Topology
open scoped Classical
namespace MobiusOverlaps

def bits (x : ℝ) := log x / log 2

def information (p : ℝ) := -p * bits p

variable {X Y : Type} [Fintype X]

def mass (f : X → Y) (y : Y) := (multiplicity f y : ℝ) / Fintype.card X

def entropy (f : X → Y) := ∑ y : range f, information (mass f y.val)

theorem entropy_uniform (f : X → Y) {k N : ℕ} (hk : 0 < k) (hn : 0 < N)
    (count : (range f).ncard = N) (total : Fintype.card X = k * N)
    (fibre : ∀ y : range f, multiplicity f y.val = k) :
    entropy f = bits N := by
  have pn : 0 < (N : ℝ) := by positivity
  have pk : 0 < (k : ℝ) := by positivity
  have prob (y : range f) : mass f y.val = (N : ℝ)⁻¹ := by
    rw [mass,fibre,total,Nat.cast_mul]
    field_simp
  have size : Fintype.card (range f) = N := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,count]
  simp only [entropy,prob,Finset.sum_const,Finset.card_univ,size,nsmul_eq_mul,information,bits,
    log_inv,neg_div,neg_mul_neg,←mul_assoc,mul_inv_cancel₀ pn.ne',one_mul]

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem bits_two : bits 2 = 1 := div_self log_two_pos.ne'

theorem bits_pow (x : ℝ) (n : ℕ) : bits (x^n) = n * bits x := by
  rw [bits,bits,log_pow,mul_div_assoc]

theorem bits_four : bits 4 = 2 := by
  rw [show (4 : ℝ) = 2^2 by norm_num,bits_pow,bits_two]
  norm_num

namespace Example

theorem full_entropy (n : ℕ) : entropy (full n) = 2*n := by
  rw [entropy_uniform _ (by decide : 0<1) (by positivity) (full_count n)
    (by rw [spellings_card,one_mul]) (full_fibre n),Nat.cast_pow,Nat.cast_ofNat,bits_pow,bits_four,mul_comm]

theorem restricted_entropy (n : ℕ) : entropy (restricted n) = n := by
  rw [entropy_uniform _ (by positivity : 0<2^n) (by positivity) (restricted_count n)
    (by rw [spellings_card,←mul_pow]; norm_num) (restricted_fibre n),
    Nat.cast_pow,Nat.cast_ofNat,bits_pow,bits_two,mul_one]

theorem entropy_rates :
    Tendsto (fun n : ℕ => entropy (full n) / n) atTop (𝓝 2) ∧
    Tendsto (fun n : ℕ => entropy (restricted n) / n) atTop (𝓝 1) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [full_entropy,mul_div_cancel_right₀ _ (by positivity)]
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [restricted_entropy,div_self (by positivity)]

end Example
end MobiusOverlaps
