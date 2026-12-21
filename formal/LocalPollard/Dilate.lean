import LocalPollard.DilateWindow

/-! The sharp cost for an arbitrary sliding length, without a divisibility assumption. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h a b r z : ℝ} {n : ℕ}

private theorem dilate_trial_eq (p q a h z : ℝ) (hr : 0 < r) :
    r^2 * trial (p/r-2*(h/r)) (q/r) (a*(1-h/r)) (z/r) =
      trial (p-2*h) q (a*(r-h)-(r-1)) z := by
  unfold trial
  field_simp
  ring

/-- Scaling the grid exactly loses `a*h + (1-a)*(r-1)` from the test parameter.
The input margin is measured in the original coordinates. -/
theorem pollard_dilate_trial (hp : Band P) (hq : Band Q) (ht : Profile T)
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hT : Tested T h a) (hr : 1 ≤ r) (he : (n : ℝ)*(h/r) = 1)
    (hb : b ≤ a*(r-h)-(r-1))
    (hz : 0 ≤ z) (hzp : z ≤ max 0 (mass P-2*h)) (hzq : z ≤ mass Q)
    (hzb : z ≤ max 0 b) :
    trial (max 0 (mass P-2*h)) (mass Q) (max 0 b) z ≤ triple P Q T := by
  rcases hz.eq_or_lt with heq | hzpos
  · simpa only [← heq, trial, zero_mul] using triple_nn hp hq ht
  have hp0 : 0 ≤ mass P-2*h := by
    by_contra! hn
    rw [max_eq_left hn.le] at hzp
    exact hzpos.not_ge hzp
  have hb0 : 0 ≤ b := by
    by_contra! hn
    rw [max_eq_left hn.le] at hzb
    exact hzpos.not_ge hzb
  rw [max_eq_right hp0] at hzp ⊢
  rw [max_eq_right hb0] at hzb ⊢
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hdP : mass (dilate P r) = mass P/r :=
    (eq_div_iff hr0.ne').mpr ((mul_comm _ r).trans (dilate_mass hp hr0))
  have hdQ : mass (dilate Q r) = mass Q/r :=
    (eq_div_iff hr0.ne').mpr ((mul_comm _ r).trans (dilate_mass hq hr0))
  have hzp' : z/r ≤ mass (dilate P r) - 2*(h/r) := by
    rw [hdP, ← mul_div_assoc, ← sub_div]
    exact div_le_div_of_nonneg_right hzp hr0.le
  have hzq' : z/r ≤ mass (dilate Q r) := by
    rw [hdQ]
    exact div_le_div_of_nonneg_right hzq hr0.le
  have hzb' : z/r ≤ a*(1-h/r) := by
    rw [div_le_iff₀ hr0, mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ hr0.ne']
    linarith only [hzb, hb, hr]
  have hzr := div_nonneg hz hr0.le
  have hcost := pollard_trial (dilate_band hp hr) (dilate_band hq hr)
    (dilate_profile (padRight_profile ht) r) (div_pos hh hr0) he ha ha1
    (dilate_tested ht hh hh1 hT hr0) hzr (hzp'.trans (le_max_right _ _)) hzq' hzb'
  have hu := (trial_mono_left hzr (le_max_right (0 : ℝ)
    (mass (dilate P r)-2*(h/r))) _ _).trans hcost
  have hv := mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  rw [hdP, hdQ, dilate_trial_eq _ _ _ _ _ hr0, dilate_test_triple hp hq T hr0] at hv
  exact (trial_mono_test hz hb _ _).trans hv

theorem pollard_dilate (hp : Band P) (hq : Band Q) (ht : Profile T)
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hT : Tested T h a) (hr : 1 ≤ r) (he : (n : ℝ)*(h/r) = 1)
    (hb : b ≤ a*(r-h)-(r-1)) :
    sharpCost (max 0 (mass P-2*h)) (mass Q) (max 0 b) ≤ triple P Q T := by
  obtain ⟨hz,hzp,hzq,hzb⟩ := centre_ok (le_max_left (0 : ℝ) (mass P-2*h))
    hq.mass_nn (le_max_left (0 : ℝ) b)
  exact pollard_dilate_trial hp hq ht hh hh1 ha ha1 hT hr he hb hz hzp hzq hzb

/-- The sharp interior bound for any real mesh length in `(0,1]`. -/
theorem pollard_any (hp : Band P) (hq : Band Q) (ht : Profile T)
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : Tested T h a) :
    sharpCost (max 0 (mass P-2*h)) (mass Q) (max 0 (a-h)) ≤ triple P Q T := by
  obtain ⟨n,r,hr,hr',he⟩ := reciprocal_mesh hh
  apply pollard_dilate hp hq ht hh hh1 ha ha1 hT hr he
  linarith only [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hr'.le)]

/-- Uniform linear error with no restriction on the reciprocal of the mesh. -/
theorem pollard_any_uniform (hp : Band P) (hq : Band Q) (ht : Profile T)
    (hh : 0 < h) (hh1 : h ≤ 1) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hT : Tested T h a) :
    sharpCost (mass P) (mass Q) a ≤ triple P Q T + 3*h := by
  have hq' : mass Q ∈ Icc (0 : ℝ) 1 := ⟨hq.mass_nn,hq.mass_le⟩
  have hp0 : 0 ≤ max 0 (mass P-2*h) := le_max_left _ _
  have hple : max 0 (mass P-2*h) ≤ mass P := max_le hp.mass_nn
    (sub_le_self _ (by positivity))
  have ha0 : 0 ≤ max 0 (a-h) := le_max_left _ _
  have hale : max 0 (a-h) ≤ a := max_le ha (sub_le_self _ hh.le)
  have h₁ := sharpCost_drop hp0 hple hq' (show a ∈ Icc (0 : ℝ) 1 from ⟨ha,ha1⟩)
  have h₂ := sharpCost_drop ha0 hale hq'
    (show max 0 (mass P-2*h) ∈ Icc (0 : ℝ) 1 from ⟨hp0,hple.trans hp.mass_le⟩)
  rw [sharpCost_turn a, sharpCost_turn (max 0 (a-h))] at h₂
  linarith only [h₁, h₂, pollard_any hp hq ht hh hh1 ha ha1 hT,
    le_max_right (0 : ℝ) (mass P-2*h), le_max_right (0 : ℝ) (a-h)]

end LocalPollard
