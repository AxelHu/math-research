import SeparatedIndicators.Slope
import Mathlib.Data.Real.ConjExponents

/-!
The dimension-free threshold. Here u is an adjacent height ratio,
r is the q-th root of a tail ratio, and M bounds consecutive weights.
-/

noncomputable section
namespace SeparatedIndicators

def admissible (q u r : ℝ) := (u+r)^q ≤ u+r^q

def cutoff (p q M : ℝ) := ((1+M)^q⁻¹-M^q⁻¹)^p

variable {q u r p M : ℝ}

theorem admissible_iff (hu : 0 < u) :
    admissible q u r ↔ sec q r (u+r) ≤ 1 := by
  rw [admissible,sec,add_sub_cancel_right,div_le_iff₀ hu,one_mul,sub_le_iff_le_add]

theorem admissible_barrier (hq : 1 < q) (hu : 0 < u) (hr : 0 < r)
    (h : admissible q u r) : u+r < 1 := by
  have hs := (secant_high hq hr (lt_add_of_pos_left r hu)).trans_le
    ((admissible_iff hu).mp h)
  by_contra! ht
  have he := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1) ht (sub_pos.mpr hq).le
  rw [Real.one_rpow] at he
  exact hs.not_ge he

theorem admissible_strict (hq : 1 < q) (hu : 0 < u) (hr : 0 < r)
    {R : ℝ} (hR : r < R) (h : admissible q u R) :
    (u+r)^q < u+r^q := by
  have hl := (secant_strict hq hr (lt_add_of_pos_left r hu) hR
    (add_lt_add_right hR u) (lt_add_of_pos_left R hu)).trans_le
    ((admissible_iff hu).mp h)
  rwa [sec,add_sub_cancel_right,div_lt_iff₀ hu,one_mul,sub_lt_iff_lt_add] at hl

theorem base_pos (hpq : p.HolderConjugate q) (hM : 0 < M) :
    0 < (1+M)^q⁻¹-M^q⁻¹ :=
  sub_pos.mpr (Real.rpow_lt_rpow hM.le (lt_add_of_pos_left _ zero_lt_one) hpq.symm.inv_pos)

theorem cutoff_pos (hpq : p.HolderConjugate q) (hM : 0 < M) : 0 < cutoff p q M :=
  Real.rpow_pos_of_pos (base_pos hpq hM) _

theorem ratio_factor (hpq : p.HolderConjugate q) (hu : 0 < u) (hM : 0 < M) :
    u+(M*u)^q⁻¹ = (u^p⁻¹+M^q⁻¹)*u^q⁻¹ := by
  rw [add_mul,← Real.rpow_add hu,hpq.inv_add_inv_eq_one,Real.rpow_one,
    Real.mul_rpow hM.le hu.le]

theorem cutoff_iff (hpq : p.HolderConjugate q) (hu : 0 < u) (hM : 0 < M) :
    admissible q u ((M*u)^q⁻¹) ↔ u ≤ cutoff p q M := by
  rw [admissible,ratio_factor hpq hu hM,
    Real.rpow_inv_rpow (mul_pos hM hu).le hpq.symm.ne_zero,
    Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_inv_rpow hu.le hpq.symm.ne_zero,
    show u+M*u = (1+M)*u by ring,mul_le_mul_iff_left₀ hu]
  have he : ((1+M)^q⁻¹)^q = 1+M :=
    Real.rpow_inv_rpow (by positivity) hpq.symm.ne_zero
  conv_lhs => rhs; rw [← he]
  rw [Real.rpow_le_rpow_iff (by positivity) (by positivity) hpq.symm.pos,
    ← le_sub_iff_add_le,cutoff]
  have hc := Real.rpow_le_rpow_iff (Real.rpow_nonneg hu.le p⁻¹)
    (base_pos hpq hM).le hpq.pos
  rw [Real.rpow_inv_rpow hu.le hpq.ne_zero] at hc
  exact hc.symm

theorem cutoff_lt_one (hpq : p.HolderConjugate q) (hM : 0 < M) :
    M*cutoff p q M < 1 := by
  have hu := cutoff_pos hpq hM
  have hr := Real.rpow_pos_of_pos (mul_pos hM hu) q⁻¹
  have he := (cutoff_iff hpq hu hM).mpr le_rfl
  have hl := (lt_add_of_pos_left _ hu).trans (admissible_barrier hpq.symm.lt hu hr he)
  have ht := Real.rpow_lt_rpow hr.le hl hpq.symm.pos
  rwa [Real.rpow_inv_rpow (mul_pos hM hu).le hpq.symm.ne_zero,Real.one_rpow] at ht

theorem below_cutoff (hpq : p.HolderConjugate q) (hu : 0 < u) (hM : 0 < M)
    (hr : 0 < r) (hc : u ≤ cutoff p q M) (ht : r^q < M*u) :
    (u+r)^q < u+r^q := by
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg hr.le q) ht hpq.symm.inv_pos
  rw [Real.rpow_rpow_inv hr.le hpq.symm.ne_zero] at hlt
  exact admissible_strict hpq.symm.lt hu hr hlt ((cutoff_iff hpq hu hM).mpr hc)

end SeparatedIndicators
