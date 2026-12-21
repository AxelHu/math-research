import LocalPollard.Excess
import LocalPollard.Grid

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

variable {η : ℝ}

theorem cap_one (hp : Band P) (hh : 0 < h) : Cap P h 1 := by
  intro x
  have hi := intervalIntegral.integral_mono_on (show x ≤ x+h by linarith)
    (hp.ii _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun u _ => hp.top u)
  simpa only [block, intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul,
    add_sub_cancel_left] using hi

theorem grid_cross_le (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) :
    (∑ i ∈ Finset.range n, block P (i*h) h * block Q (i*h) h) ≤
      ∫ t in -h..h, cross P Q t := by
  have hi := near_product_int hp hq hh (cap_one hq hh)
  have hs : ∀ x ∉ Icc (0 : ℝ) 1, P x * nearAvg Q h x = 0 := fun x hx => by
    rw [hp.out x hx, zero_mul]
  rw [integral_cross hp hq]
  change _ ≤ mass (fun x => P x * nearAvg Q h x)
  rw [← block_sum hi hs he]
  apply Finset.sum_le_sum
  intro i _
  let a := (i : ℝ)*h
  change (∫ x in a..a+h, P x) * block Q a h ≤ ∫ x in a..a+h, P x * nearAvg Q h x
  rw [← intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_mono_on (by linarith) ((hp.ii _ _).mul_const _)
    hi.intervalIntegrable
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (hp.nn x)
  apply intervalIntegral.integral_mono_interval (by linarith [hx.2]) (by linarith)
    (by linarith [hx.1]) (ae_of_all _ hq.nn) (hq.ii _ _)

theorem grid_cross_floor (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) (hp' : ∀ i : ℕ, block P (i*h) h ≤ d*h)
    (hq' : ∀ i : ℕ, block Q (i*h) h ≤ d*h) :
    d*h*(mass P + mass Q - d) ≤ ∫ t in -h..h, cross P Q t := by
  apply le_trans _ (grid_cross_le hp hq hh he)
  have hs := Finset.sum_le_sum (s := Finset.range n) (fun i _ => show
      d*h*(block P (i*h) h + block Q (i*h) h - d*h) ≤
      block P (i*h) h * block Q (i*h) h from by
        linarith only [mul_nonneg (sub_nonneg.mpr (hp' i)) (sub_nonneg.mpr (hq' i))])
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    block_sum hp.int hp.out he, block_sum hq.int hq.out he, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_left_comm (n : ℝ) d h, he, mul_one] at hs
  exact hs

/-- The lower bound for the overlap and the upper bound for the
transformed cost are integrated with exactly the same shift. -/
theorem coupled_average (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α)
    (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hp' : ∀ u, block P u (2*h) ≤ 3*(1-α)*h)
    (hq' : ∀ u, block Q u (2*h) ≤ 3*(1-α)*h)
    (hs : 1-α + 2*η ≤ mass P + mass Q)
    (hsmall : ∀ t : ℝ, |t| ≤ h → cross P Q t ≤ η/2) :
    (3*η/2) * (∫ t in -h..h, cross P Q t) ≤
      6*(1-α)*h * triple P Q T := by
  have ha := weighted_band hp hq hr
  have hb := weighted_band hq hp hr
  have hi := (continuous_cross ha hq).intervalIntegrable (-h) h (μ := volume)
  have hj := ((continuous_cross hb hp).comp continuous_neg).intervalIntegrable
    (-h) h (μ := volume)
  change IntervalIntegrable (fun t => cross (weighted Q P T) P (-t)) volume (-h) h at hj
  have bound (t : ℝ) (ht' : t ∈ Icc (-h) h) : (3*η/2) * cross P Q t ≤
      cross (weighted P Q T) Q t + cross (weighted Q P T) P (-t) := by
    obtain ⟨hm,hj',_,heq,_,hcon,_⟩ := inner_transform hp hq hr hin (abs_le.mpr ht')
    apply le_trans _ (two_weights hp hq hr t)
    apply le_trans _ (cost_unit hm hj' hr hh he ht)
    rw [← heq, mul_comm (3*η/2)]
    apply mul_le_mul_of_nonneg_left _ hm.mass_nn
    linarith only [hcon,hs,heq,hsmall t (abs_le.mpr ht')]
  have hab := intervalIntegral.integral_mono_on (neg_le_self hh.le)
    (((continuous_cross hp hq).intervalIntegrable (-h) h).const_mul (3*η/2))
    (hi.add hj) bound
  change (∫ t in -h..h, 3*η/2 * cross P Q t) ≤
    ∫ t in -h..h, cross (weighted P Q T) Q t + cross (weighted Q P T) P (-t) at hab
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi hj,
    intervalIntegral.integral_comp_neg, neg_neg] at hab
  have h₁ := cross_integral_le ha hq hh hq'
  have h₂ := cross_integral_le hb hp hh hp'
  change _ ≤ 3*(1-α)*h * triple P Q T at h₁
  change _ ≤ 3*(1-α)*h * triple Q P T at h₂
  rw [triple_swap hq.int hp.int hr] at h₂
  linarith only [hab,h₁,h₂]

end LocalPollard
