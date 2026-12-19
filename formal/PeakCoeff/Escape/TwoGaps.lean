import PeakCoeff.Escape.Concatenate

/-! The displacement of one periodic return and of two alternating
returns. Both competitors give lower bounds for the *actual* supremum. -/

noncomputable section
namespace PeakEscape
open PeakDigits PeakWindow Real

def weight (s r : ℕ) := ((s:ℝ)⁻¹)^r
def fixed (s r : ℕ) := 2*contact s*weight s r/(1-weight s r)
def mixed (s r n : ℕ) :=
  2*contact s*weight s r*(1+weight s n)/(1-weight s r*weight s n)

theorem gap_formula (s n : ℕ) (d : ℝ) :
    gapMap s n d = weight s n*(2*contact s+d) := by
  rw [gapMap,weight,inv_pow,div_eq_mul_inv,mul_comm]

variable {s r n : ℕ} (hs : 3≤s)
include hs

theorem weight_pos (r : ℕ) : 0<weight s r := by
  have := positive hs
  unfold weight
  positivity

theorem weight_lt (hr : 0<r) : weight s r<1 :=
  pow_lt_one₀ (inv_nonneg.mpr (positive hs).le)
    (inv_lt_one_of_one_lt₀ (large hs)) hr.ne'

theorem fixed_positive (hr : 0<r) : 0<fixed s r := by
  have := contact_pos s
  have := weight_pos hs r
  have := sub_pos.mpr (weight_lt hs hr)
  unfold fixed
  positivity

theorem product_lt (hr : 0<r) (hn : 0<n) : weight s r*weight s n<1 :=
  mul_lt_one_of_nonneg_of_lt_one_left (weight_pos hs r).le (weight_lt hs hr)
    (weight_lt hs hn).le

theorem mixed_positive (hr : 0<r) (hn : 0<n) : 0<mixed s r n := by
  have := contact_pos s
  have := weight_pos hs r
  have := weight_pos hs n
  have := sub_pos.mpr (product_lt hs hr hn)
  unfold mixed
  positivity

theorem fixed_eq (hr : 0<r) : gapMap s r (fixed s r)=fixed s r := by
  have h := sub_pos.mpr (weight_lt hs hr)
  rw [gap_formula,fixed]
  field_simp
  ring

theorem mixed_eq (hr : 0<r) (hn : 0<n) :
    gapMap s r (mixed s n r) = mixed s r n := by
  have h := sub_pos.mpr (product_lt hs hr hn)
  rw [gap_formula,mixed,mixed,mul_comm (weight s n) (weight s r)]
  field_simp
  ring

theorem pure_average (δ : ℝ) (hr : Odd r) :
    2*mean s δ + 2*reward s δ (fixed s r)/(r:ℝ) ≤ average s (-angle s+δ) :=
  fixed_block hs _ _ hr (fixed_eq hs hr.pos)

theorem mixed_average (δ : ℝ) (hr : Odd r) (hn : Odd n) :
    2*mean s δ+2*(reward s δ (mixed s r n)+reward s δ (mixed s n r))/((r:ℝ)+n)
      ≤ average s (-angle s+δ) := by
  have h := Walk.one hs δ (mixed s n r) hr
  have k := Walk.one hs δ (mixed s r n) hn
  rw [mixed_eq hs hr.pos hn.pos] at h
  rw [mixed_eq hs hn.pos hr.pos] at k
  have w := (h.append k).closed hs (by have := hr.pos; omega)
  rw [Nat.cast_add] at w
  exact w

end PeakEscape
