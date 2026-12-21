import ReflectedPins.AffineReserve

/-! First choose a small common density cutoff, then a shear plan, smoothing width and relative bill. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

theorem low_rate (p : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ (d : ℝ) (A : Plan 1 1 d (1-d)) (K : ℕ) (t : ℝ),
      0 < d ∧ 0 < K ∧ 0 < t ∧ reserveRate A p K d t ≤ r := by
  let d := r/(6*((p:ℝ)+1))
  have hd : 0 < d := by unfold d; positivity
  have hh : ((1:ℕ):ℝ)-1 < d := by norm_num; exact hd
  obtain ⟨A,hA⟩ := Plan.exists_plan (r:=1) (ρ:=1-d) hh
    (by norm_num) (by linarith only [hd]) hd 1
  rw [Nat.cast_one] at hA
  let z := d/(A.constant+3)
  have ha : 0 < A.constant+3 := by linarith only [A.constant_pos]
  have hz : 0 < z := div_pos hd ha
  obtain ⟨K,hK⟩ := exists_nat_gt (1/z)
  have hk : 0 < (K:ℝ) := (div_pos zero_lt_one hz).trans hK
  refine ⟨d,A,K,z*d,hd,Nat.cast_pos.mp hk,mul_pos hz hd,?_⟩
  have hk' : 1/(K:ℝ) ≤ z := by
    apply (div_le_iff₀ hk).mpr
    rw [mul_comm]
    exact ((div_lt_iff₀ hz).mp hK).le
  have hb : (A.constant+3)*(1/(K:ℝ)+z*d/d) ≤ 2*d := by
    rw [mul_div_cancel_right₀ _ hd.ne']
    have hz' : z*(A.constant+3)=d := div_mul_cancel₀ _ ha.ne'
    linarith only [hz',mul_le_mul_of_nonneg_left hk' ha.le]
  have hg : patchCost 1 A.δ+(A.constant+3)*(1/(K:ℝ)+z*d/d) ≤ 3*d :=
    by linarith only [hA,hb]
  have he : d*(6*((p:ℝ)+1)) = r := div_mul_cancel₀ _ (by positivity)
  unfold reserveRate
  linarith only [he,hd,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) p),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) p) hd.le]

end Shear

end ReflectedPins
