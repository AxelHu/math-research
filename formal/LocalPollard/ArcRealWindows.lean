import LocalPollard.ArcRealFold

/-! The sliding-window test, including the saturated branch. Its lower
bound is attained by starting immediately after the test arc. -/

open MeasureTheory Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open Arc PeriodicScore

variable {d k h a : ℝ}

private theorem arc_tail_lower (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (t u : ℝ) :
    max (a+d-1) 0 ≤ ∫ x in u..u+d, arc a t x := by
  have hf := arc_profile a t
  have he := intervalIntegral.integral_add_adjacent_intervals (hf.ii u (u+d)) (hf.ii _ (u+1))
  rw [arc_full ha] at he
  have hu := intervalIntegral.integral_mono_on (a := u+d) (b := u+1)
    (by linarith only [hd.2]) (hf.ii _ _) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun x _ => hf.top x)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hu
  exact max_le (by linarith only [he,hu])
    (intervalIntegral.integral_nonneg (by linarith only [hd.1]) (fun x _ => hf.nn x))

private theorem arc_tail_min (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (t : ℝ) :
    (∫ x in Int.fract t..Int.fract t+d, arc a t x) = max (a+d-1) 0 := by
  let w := min d (1-a)
  have hw : 0 ≤ w := le_min hd.1 (sub_nonneg.mpr ha.2)
  have hwd : w ≤ d := min_le_left _ _
  have hwa : w ≤ 1-a := min_le_right _ _
  have hp : Profile (fun x => arc a t (x + Int.fract t)) :=
    (arc_profile a t).comp (g := fun x => x + Int.fract t) (by fun_prop)
  have hf (x : ℝ) (hx : 0 < x) (hu : x ≤ d) :
      arc a t (x + Int.fract t) = if 1-a < x then 1 else 0 := by
    unfold arc
    rw [show t-(x+Int.fract t) = -x + (⌊t⌋ : ℝ) by unfold Int.fract; ring,
        Int.fract_add_intCast, ← Int.fract_add_one,
        Int.fract_eq_self.mpr ⟨by linarith only [hu,hd.2],by linarith only [hx]⟩]
    congr 1
    exact propext ⟨by intro h; linarith,by intro h; linarith⟩
  have hlo : (∫ x in (0 : ℝ)..w, arc a t (x+Int.fract t)) = ∫ _ in (0 : ℝ)..w, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hw]
    refine ae_of_all _ fun x hx => ?_
    rw [hf x hx.1 (hx.2.trans hwd), if_neg (hx.2.trans hwa).not_gt]
  have hhi : (∫ x in w..d, arc a t (x+Int.fract t)) = ∫ _ in w..d, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hwd]
    refine ae_of_all _ fun x hx => ?_
    rw [hf x (hw.trans_lt hx.1) hx.2, if_pos ((min_lt_iff.mp hx.1).resolve_left hx.2.not_gt)]
  calc
    _ = ∫ x in (0 : ℝ)..d, arc a t (x+Int.fract t) := by
      rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm d]
    _ = _ := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hp.ii 0 w) (hp.ii _ d), hlo, hhi,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      unfold w
      rcases le_total d (1-a) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith only [h] : a+d-1 ≤ 0)]
        ring
      · rw [min_eq_right h, max_eq_left (by linarith only [h] : 0 ≤ a+d-1)]
        ring

private theorem scale_block (ha : a ∈ Icc (0 : ℝ) 1) (hk : k*h = 1+d) (θ u : ℝ) :
    k * block (target θ a k) u h =
      a + ∫ x in k*u..k*u+d, farArc θ a x := by
  let t := θ+(a-1)/2
  have hf : Profile (farArc θ a) := arc_profile a t
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := u) (b := u+h) (farArc θ a) k
  rw [smul_eq_mul, mul_add, hk, ← add_assoc] at hi
  unfold block target Drift.output
  simp only [mul_zero, zero_add]
  rw [hi, ← intervalIntegral.integral_add_adjacent_intervals (hf.ii (k*u) (k*u+1))
    (hf.ii _ (k*u+1+d)), add_right_comm (k*u) 1,
    ← intervalIntegral.integral_comp_add_right (farArc θ a) 1]
  have he (x : ℝ) : farArc θ a (x+1) = farArc θ a x := arc_periodic a t x
  simp_rw [he]
  rw [show (∫ x in k*u..k*u+1, farArc θ a x) = a from arc_full ha t (k*u)]

/-- This equivalence gives the exact test threshold with no asymptotic error. -/
theorem tested_iff (ha : a ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hk : k*h = 1+d) (θ b : ℝ) :
    Tested (target θ a k) h b ↔ b ≤ (a+max (a+d-1) 0)/(1+d) := by
  have hd' : 0 < 1+d := by linarith only [hd.1]
  have hk' : 0 < k := pos_of_mul_pos_left (hk.symm ▸ hd' : 0 < k*h) hh.1.le
  rw [le_div_iff₀ hd', ← hk, ← mul_assoc, mul_comm b k, mul_assoc]
  constructor
  · intro ht
    let t := θ+(a-1)/2
    let u := Int.fract t/k
    have hu : k*u = Int.fract t := mul_div_cancel₀ _ hk'.ne'
    have hu0 : 0 ≤ u := div_nonneg (Int.fract_nonneg _) hk'.le
    have hu1 : u ≤ h := by
      apply le_of_mul_le_mul_left _ hk'
      rw [hu,hk]
      linarith only [Int.fract_lt_one t,hd.1]
    have he := mul_le_mul_of_nonneg_left (ht u hu0 (by linarith only [hu1,hh.2])) hk'.le
    rw [scale_block ha hk,hu,farArc,arc_tail_min ha hd] at he
    exact he
  · intro hb u _ _
    apply le_of_mul_le_mul_left _ hk'
    rw [scale_block ha hk]
    exact hb.trans (add_le_add_right (arc_tail_lower ha hd _ _) _)

end LocalPollard.ArcReal
