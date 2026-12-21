import LocalPollard.Coupled

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

variable {η : ℝ}

theorem clip_cost (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α) (hd : 0 ≤ 1-α) :
    mass P * (mass Q - mass (gridClip Q n h (1-α))) ≤ triple P Q T := by
  have h₁ := cost_excess hp hq hr hh he ht
  rw [excess, Finset.sum_sub_distrib, block_sum hq.int hq.out he,
    ← gridClip_mass_cells hq hh hd he] at h₁
  exact h₁

theorem cross_mono {P' Q' : ℝ → ℝ}
    (hp : Band P) (hq : Band Q) (hp' : Band P') (hq' : Band Q')
    (hP : ∀ x, P' x ≤ P x) (hQ : ∀ y, Q' y ≤ Q y) (t : ℝ) :
    cross P' Q' t ≤ cross P Q t := by
  apply integral_mono (Transform.band_meet hp' hq' t).int (Transform.band_meet hp hq t).int
  intro x
  exact mul_le_mul (hP x) (hQ _) (hq'.nn _) (hp.nn _)

/-- Clip only in the case of uniformly small overlap. Both estimates
in the comparison contain the complement density, even as it vanishes. -/
theorem large_cross (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α) (hd : 0 < 1-α)
    (hη : 0 < η) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (hP : 2*η < mass P) (hQ : 2*η ≤ mass Q)
    (hs : 1-α+5*η/2 ≤ mass P + mass Q) (hj : triple P Q T ≤ η^2/2) :
    ∃ t : ℝ, |t| ≤ h ∧ η/2 ≤ cross P Q t := by
  by_contra! htiny
  let U := gridClip P n h (1-α)
  let V := gridClip Q n h (1-α)
  have hu : Band U := gridClip_band hp hh hd.le n
  have hv : Band V := gridClip_band hq hh hd.le n
  have h₁ : ∀ x, U x ≤ P x := gridClip_le hp.toProfile hh hd.le n
  have h₂ : ∀ x, V x ≤ Q x := gridClip_le hq.toProfile hh hd.le n
  have hu' : ∀ x ∉ Icc h (1-h), U x = 0 :=
    fun x hx => le_antisymm ((h₁ x).trans_eq (hin x hx)) (hu.nn x)
  have hc := clip_cost hp hq hr hh he ht hd.le
  have hc' := clip_cost hq hp hr hh he ht hd.le
  rw [triple_swap hq.int hp.int hr] at hc'
  have hq' : mass Q - mass V < η/4 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ mass P by linarith)
    unfold V
    linarith only [hc,hj,mul_lt_mul_of_pos_right hP hη]
  have hp' : mass P - mass U ≤ η/4 := by
    apply le_of_mul_le_mul_left _ (show 0 < mass Q by linarith)
    unfold U
    linarith only [hc',hj,mul_le_mul_of_nonneg_right hQ hη.le]
  have hsum : 1-α + 2*η < mass U + mass V := by linarith only [hs,hp',hq']
  have hlow := grid_cross_floor hu hv hh he
    (gridClip_block_le hp.toProfile hh hd.le n)
    (gridClip_block_le hq.toProfile hh hd.le n)
  have h' := coupled_average hu hv hr hh he ht hu'
    (gridClip_two_h hp.toProfile hh hd.le n)
    (gridClip_two_h hq.toProfile hh hd.le n)
    hsum.le (fun t ht' => (cross_mono hp hq hu hv h₁ h₂ t).trans (htiny t ht').le)
  have hcost := (cost_le_of_le hp hq hu hv hr h₁ h₂).trans hj
  have hlo : (1-α)*h*(2*η) < ∫ t in -h..h, cross U V t :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith only [hsum]) (mul_pos hd hh)) hlow
  linarith only [h',mul_lt_mul_of_pos_left hlo hη,
    mul_le_mul_of_nonneg_left hcost (mul_pos hd hh).le]

end LocalPollard
