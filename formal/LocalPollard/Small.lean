import LocalPollard.Full

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

variable {η : ℝ}

theorem interior_width (hp : Band P) (hh : 2*h ≤ 1)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0) : mass P ≤ 1-2*h := by
  have hi : h ≤ 1-h := by linarith
  have hb : mass P = ∫ x in h..1-h, P x := by
    rw [mass, intervalIntegral.integral_of_le hi, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hin).symm
  rw [hb]
  have hs := intervalIntegral.integral_mono_on hi (hp.ii _ _)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => hp.top x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hs
  linarith only [hs]

theorem masked_fraction {p q j g N : ℝ}
    (hh : h ≤ 1/4) (hη : 0 < η) (ha : 3*η/2 ≤ α)
    (hp : 2*η < p) (hq : q ≤ 1) (hs : 1-α+5*η/2 ≤ p+q) (hj : j ≤ η^2/2)
    (hc : p*(N*(α*h/2)) ≤ j)
    (hg : α*(1-h)*g ≤ j + (1-q)*(N*(2*α*h))) :
    g ≤ 2*p/3 := by
  have hp' : 0 < p := by linarith
  have ha' : 0 < α := by linarith
  have hb : p*(α*(1-h)*g) ≤ j*(p+4*(1-q)) := by
    linarith only [mul_le_mul_of_nonneg_left hg hp'.le,
      mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq)]
  have ha₂ : 5*η^2 ≤ α*(p+2*η) := by
    linarith only [mul_le_mul ha (show 4*η ≤ p+2*η by linarith)
      (by positivity) ha'.le, sq_pos_of_pos hη]
  have factor : η^2*(p+4*(1-q)) ≤ α*p^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hp.le) (sub_nonneg.mpr ha₂),
      mul_le_mul_of_nonneg_left hs (sq_nonneg η)]
  have hu : (1-h)*g ≤ p/2 := by
    apply le_of_mul_le_mul_left _ (mul_pos hp' ha')
    linarith only [hb,factor,mul_le_mul_of_nonneg_right hj
      (show 0 ≤ p+4*(1-q) by linarith)]
  by_contra! hlarge
  linarith only [hu,mul_le_mul (show (3 : ℝ)/4 ≤ 1-h by linarith) hlarge.le
    (by positivity) (show 0 ≤ 1-h by linarith),
    mul_lt_mul_of_pos_left hlarge (show (0 : ℝ) < 3/4 by norm_num),
    mul_le_mul_of_nonneg_right (show (3 : ℝ)/4 ≤ 1-h by linarith)
      (show 0 ≤ g by linarith)]

theorem small_cross (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α)
    (hh' : h ≤ 1/4) (hη : 0 < η) (ha : 3*η/2 ≤ α)
    (hP : 2*η < mass P) (hs : 1-α+5*η/2 ≤ mass P + mass Q)
    (hj : triple P Q T ≤ η^2/2) :
    ∃ t : ℝ, |t| ≤ h ∧ cross P Q t ≤ mass P - η^2/4 := by
  let s := full Q n h α
  have ha' : 0 ≤ α := by linarith
  have hm : mass (gridMask P s h) ≤ 2 * mass P / 3 :=
    masked_fraction hh' hη ha hP hq.mass_le hs hj
      (cost_full hp hq hr hh he ht) (masked_cost hp hq hr hh ha' he ht s)
  have hv := opposite_band hq
  obtain ⟨t,hsmall,heq⟩ := avg_shift hp hv hh
  have hlow := mask_cross_loss hp hq hh he α
  rw [integral_cross hp hv, ← heq] at hlow
  have hrest : 2*η/3 ≤ mass P - mass (gridMask P s h) := by linarith
  have hprod := mul_le_mul hrest ha (show 0 ≤ 3*η/2 by positivity)
    (show 0 ≤ mass P - mass (gridMask P s h) by linarith)
  have hd : η^2/4 ≤ cross P (opposite Q) t := by
    apply le_of_mul_le_mul_left _ hh
    unfold s at hprod
    linarith only [hlow,mul_le_mul_of_nonneg_right hprod hh.le]
  exact ⟨t,abs_le.mpr hsmall,by linarith only [hd,cross_opposite hp hq t]⟩

end LocalPollard
