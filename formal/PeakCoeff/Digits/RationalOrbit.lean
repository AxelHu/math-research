import PeakCoeff.Digits.Primitive

/-! Persistent Fourier mass along a multiplicative orbit forces a
terminating expansion in that base. The argument only uses the genuine
digit law and the ordinary distance to the integers. -/

noncomputable section
namespace PeakDigits
open MeasureTheory PeakFlat.ActualFourierLaw PeakFlat.PhaseIntegerDistance Filter Topology

theorem residual_sub (x : ℝ) (k : ℤ) : residual (x-(k:ℝ))=residual x := by
  unfold residual
  rw [round_sub_intCast,Int.cast_sub]
  congr 1
  ring

theorem residual_mul {s : ℕ} {x : ℝ} (h : (s:ℝ)*residual x < 1/2) :
    residual ((s:ℝ)*x) = (s:ℝ)*residual x := by
  have he : |(s:ℝ)*x-(((s:ℤ)*round x:ℤ):ℝ)| = (s:ℝ)*residual x := by
    rw [Int.cast_mul,Int.cast_natCast,←mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg s)]
    rfl
  rw [←residual_sub _ ((s:ℤ)*round x),residual_small (he.trans_lt h),he]

theorem rational_of_residual {s : ℕ} {x : ℝ} (hs : 1<(s:ℝ))
    (h : Tendsto (fun n : ℕ => residual ((s:ℝ)^n*x)) atTop (𝓝 0)) :
    ∃ N : ℕ, ∃ k : ℤ, (s:ℝ)^N*x=(k:ℝ) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.const_mul (s:ℝ)).eventually_lt_const
    (show (s:ℝ)*0<1/2 by norm_num))
  let u := (s:ℝ)^N*x
  have he (m : ℕ) : residual ((s:ℝ)^(N+m)*x) = (s:ℝ)^m*residual u := by
    induction m with
    | zero => simp [u]
    | succ m ih =>
      rw [←Nat.add_assoc,pow_succ',mul_assoc,residual_mul (hN _ (Nat.le_add_right _ _)),
        ih,pow_succ',mul_assoc]
  refine ⟨N,round u,sub_eq_zero.mp (abs_eq_zero.mp ?_)⟩
  change residual u = 0
  by_contra hne
  have hpos := lt_of_le_of_ne (residual_range u).1 (Ne.symm hne)
  obtain ⟨m,hm⟩ :=
    (((tendsto_pow_atTop_atTop_of_one_lt hs).atTop_mul_const hpos).eventually
      (eventually_gt_atTop (1/2))).exists
  exact (not_lt_of_ge (residual_range _).2) ((he m).trans_gt hm)

namespace Law
variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s p ν)
include H

theorem residual_limit {x c : ℝ} (hc : 0<c)
    (h : ∀ n : ℕ, c≤‖fourier ν ((s:ℝ)^n*x)‖) :
    Tendsto (fun n : ℕ => residual ((s:ℝ)^n*x)) atTop (𝓝 0) := by
  let y := fun n : ℕ => (s:ℝ)^n*x
  let a := fun n : ℕ => ‖fourier ν (y n)‖
  let l := ⨅ n,a n
  have hl : 0<l := hc.trans_le (le_ciInf h)
  have hu : Tendsto a atTop (𝓝 l) :=
    tendsto_atTop_ciInf (H.antitone_orbit x) ⟨c,Set.forall_mem_range.2 h⟩
  have hm : Tendsto (fun n => ‖mask p (y n)‖) atTop (𝓝 1) := by
    have he (n : ℕ) : a (n+1)/a n = ‖mask p (y n)‖ := by
      have hi : a (n+1)=‖mask p (y n)‖ * a n := by
        unfold a y
        rw [pow_succ',mul_assoc,H.step,norm_mul]
      rw [hi,mul_div_cancel_right₀ _ (hc.trans_le (h n)).ne']
    have hh := (hu.comp (tendsto_add_atTop_nat 1)).div hu hl.ne'
    change Tendsto (fun n => a (n+1)/a n) atTop (𝓝 (l/l)) at hh
    simpa only [he,div_self hl.ne'] using hh
  have hp := mul_pos H.positive (sub_pos.mpr H.less)
  have ht : Tendsto (fun n => ‖phase (y n)-1‖^2) atTop (𝓝 0) := by
    have he (n : ℕ) :
        (1 - ‖mask p (y n)‖^2)/(p*(1-p)) = ‖phase (y n)-1‖^2 := by
      rw [mask_loss,sub_sub_cancel,mul_div_cancel_left₀ _ hp.ne']
    simpa only [he,one_pow,sub_self,zero_div] using
      (((hm.pow 2).const_sub 1).div_const (p*(1-p)))
  have ht' : Tendsto (fun n => ‖phase (y n)-1‖/4) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero,zero_div] using ht.sqrt.div_const 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun n => (residual_range _).1) (fun n => ?_)
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<4)).2 (nearest_integer_distance_le_phase (y n))

theorem rational_orbit {x c : ℝ} (hc : 0<c)
    (h : ∀ n : ℕ, c≤‖fourier ν ((s:ℝ)^n*x)‖) :
    ∃ N : ℕ, ∃ k : ℤ, (s:ℝ)^N*x=(k:ℝ) :=
  rational_of_residual H.large (H.residual_limit hc h)

end Law
end PeakDigits
