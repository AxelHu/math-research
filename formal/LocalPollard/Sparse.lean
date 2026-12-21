import LocalPollard.Trial
import LocalPollard.Large

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α b δ z : ℝ} {n : ℕ}

/-- A witness to a gap from a single feasible quadratic. -/
structure GapAt (P Q T : ℝ → ℝ) (b δ z : ℝ) : Prop where
  nonneg : 0 ≤ z
  left : z ≤ mass P
  right : z ≤ mass Q
  level : z ≤ b
  gap : triple P Q T + δ ≤ trial (mass P) (mass Q) b z

theorem GapAt.positive (g : GapAt P Q T b δ z) (hp : Band P) (hq : Band Q)
    (hr : Profile T) (hδ : 0 < δ) (hb : b ≤ 1) :
    0 < mass P ∧ 0 < mass Q ∧ δ ≤ mass P ∧ 0 ≤ mass P + mass Q + b - 1 := by
  have he := g.gap.trans (trial_le g.nonneg g.left g.right hb)
  have ht := triple_nn hp hq hr
  have hp' := mul_le_of_le_one_right hp.mass_nn hq.mass_le
  have hq' := mul_le_of_le_one_left hq.mass_nn hp.mass_le
  refine ⟨by linarith,by linarith,by linarith,?_⟩
  by_contra! hs
  have ha := g.gap
  unfold trial at ha
  linarith only [ha,ht,hδ,mul_nonpos_of_nonneg_of_nonpos g.nonneg
    (show mass P + mass Q + b - 1 - z ≤ 0 by linarith [g.nonneg])]

theorem cross_excess_floor (hp : Band P) (hq : Band Q)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) {d : ℝ} (hd : 0 ≤ d) :
    d*h*(mass P + mass Q - d - excess P n h d - excess Q n h d) ≤
      ∫ t in -h..h, cross P Q t := by
  have hu := gridClip_band hp hh hd n
  have hv := gridClip_band hq hh hd n
  have hl := grid_cross_floor hu hv hh he
    (gridClip_block_le hp.toProfile hh hd n)
    (gridClip_block_le hq.toProfile hh hd n)
  have hm := cross_mono hp hq hu hv
    (gridClip_le hp.toProfile hh hd n) (gridClip_le hq.toProfile hh hd n)
  have hi := intervalIntegral.integral_mono_on (neg_le_self hh.le)
    ((continuous_cross hu hv).intervalIntegrable _ _ (μ := volume))
    ((continuous_cross hp hq).intervalIntegrable _ _ (μ := volume)) (fun t _ => hm t)
  refine le_trans ?_ (hl.trans hi)
  have heq (F : ℝ → ℝ) (hf : Band F) :
      excess F n h d = mass F - mass (gridClip F n h d) := by
    rw [excess, Finset.sum_sub_distrib, block_sum hf.int hf.out he,
      gridClip_mass_cells hf hh hd he]
  rw [heq _ hp,heq _ hq]
  exact le_of_eq (by ring)

theorem gap_forces_intersection (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hα : α ≤ 1)
    (ht : Tested T h α) (hb : b ≤ α) (hδ : 0 < δ) (g : GapAt P Q T b δ z) :
    ∃ t : ℝ, |t| ≤ h ∧ (1-α)*δ ≤ cross P Q t := by
  obtain ⟨hp',hq',_,hs⟩ := g.positive hp hq hr hδ (hb.trans hα)
  have ht' := trial_separated g.nonneg g.left g.right (hb.trans hα) hs
  have ha := cost_excess hp hq hr hh he ht
  have hc := cost_excess hq hp hr hh he ht
  rw [triple_swap hq.int hp.int hr] at hc
  have hd : 0 ≤ 1-α := sub_nonneg.mpr hα
  have hk : 2*δ ≤ mass P + mass Q - (1-α) -
      excess P n h (1-α) - excess Q n h (1-α) := by
    apply le_of_mul_le_mul_left _ (mul_pos hp' hq')
    have hgap := mul_le_mul_of_nonneg_left g.gap (add_pos hp' hq').le
    have hsum : 2 * mass P * mass Q ≤ mass P + mass Q := by
      linarith only [mul_le_of_le_one_right hp.mass_nn hq.mass_le,
        mul_le_of_le_one_left hq.mass_nn hp.mass_le]
    linarith only [ht',hgap,mul_le_mul_of_nonneg_right hsum hδ.le,
      mul_le_mul_of_nonneg_left ha hq'.le,mul_le_mul_of_nonneg_left hc hp'.le,
      mul_le_mul_of_nonneg_left hb (mul_pos hp' hq').le]
  have hl := cross_excess_floor hp hq hh he hd
  obtain ⟨t,ht',heq⟩ := avg_shift hp hq hh
  rw [integral_cross hp hq, ← heq] at hl
  exact ⟨t,abs_le.mpr ht',le_of_mul_le_mul_left
    (by linarith only [hl,mul_le_mul_of_nonneg_left hk (mul_nonneg hd hh.le)]) hh⟩

end LocalPollard
