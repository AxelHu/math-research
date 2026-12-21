import LocalPollard.Sparse
import LocalPollard.Shear
import LocalPollard.Complement

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α b δ z : ℝ} {n : ℕ}

theorem opposite_price (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 < α) (ht : Tested T h α) :
    mass P * triple P (opposite Q) (gridClip T (2*n) h α) ≤
      (1 - mass Q) * (triple P Q T +
        mass P * (∫ t in -h..h, cross P (opposite Q) t)/(α*h)) := by
  let b := triple P Q T + mass P * (∫ t in -h..h, cross P (opposite Q) t)/(α*h)
  have hv := opposite_band hq
  have hw := gridClip_profile hr hh ha.le (2*n)
  have hz := weighted_band hv hp hw
  rw [triple_swap hp.int hv.int hw, ← opposite_mass hq]
  change mass P * mass (weighted (opposite Q) P (gridClip T (2*n) h α)) ≤
    mass (opposite Q) * b
  unfold mass
  rw [← integral_const_mul, ← integral_mul_const]
  refine integral_mono (hz.int.const_mul _) (hv.int.mul_const _) ?_
  intro x
  change mass P * weighted _ _ _ x ≤ opposite Q x * b
  rw [weighted_eq,mul_left_comm]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · apply mul_le_mul_of_nonneg_left _ (hv.nn x)
    unfold fibre
    simp_rw [add_comm x]
    exact shear_bound hp hq hr hh he hin ha ht hx
  simp only [hv.out x hx, zero_mul, le_refl]

theorem density_ledger (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 < α) (ht : Tested T h α) :
    α*(1-h) * mass P^2 ≤ (mass P + (1 - mass Q)) * triple P Q T +
      (1 - mass Q) * (mass P * (∫ t in -h..h, cross P (opposite Q) t)/(α*h)) := by
  have hw := gridClip_profile hr hh ha.le (2*n)
  have hs := split_cost hp hq hw fun _ hx => gridClip_unit hr hh ha.le he ht hx.1 hx.2
  have ha' := triple_int hp.int hq.int hw
  have hb := triple_int hp.int hq.int hr
  have hc := integral_mono ha' hb (by
    intro z
    exact mul_le_mul_of_nonneg_left (gridClip_le hr hh ha.le (2*n) _)
      (mul_nonneg (hp.nn _) (hq.nn _)))
  rw [integral_prod _ ha', integral_prod _ hb] at hc
  change triple P Q (gridClip T (2*n) h α) ≤ triple P Q T at hc
  linarith only [mul_le_mul_of_nonneg_left hs hp.mass_nn,
    mul_le_mul_of_nonneg_left hc hp.mass_nn, opposite_price hp hq hr hh he hin ha ht]

theorem gap_forces_missing (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ x ∉ Icc h (1-h), P x = 0)
    (ha : 0 < α) (ha' : α ≤ 1) (ht : Tested T h α)
    (hb : b ≤ α*(1-h)) (hδ : 0 < δ) (g : GapAt P Q T b δ z) :
    ∃ t : ℝ, |t| ≤ h ∧ cross P Q t ≤ mass P - α*δ := by
  have hb' : b ≤ α := by linarith [mul_pos ha hh]
  obtain ⟨hp',_,_,_⟩ := g.positive hp hq hr hδ (hb'.trans ha')
  have hq' := sub_nonneg.mpr hq.mass_le
  have hs : b ≤ mass P + (1-mass Q) := by
    by_contra! hb''
    have h₁ := trial_saturated g.left hb''.le
    have h₂ := cost_unit hp hq hr hh he ht
    linarith only [g.gap,h₁,h₂,hδ,mul_le_mul_of_nonneg_left hb' hp'.le]
  have hf := trial_full g.nonneg g.level hq' hp'.le hs
  rw [sub_sub_cancel] at hf
  have hu := density_ledger hp hq hr hh he hin ha ht
  have heq : (mass P + (1 - mass Q))*δ ≤
      (1 - mass Q) * (mass P * (∫ t in -h..h, cross P (opposite Q) t)/(α*h)) := by
    linarith only [hu,hf,mul_le_mul_of_nonneg_right hb (sq_nonneg (mass P)),
      mul_le_mul_of_nonneg_left g.gap (add_nonneg hp'.le hq')]
  obtain ⟨t,hsmall,hmean⟩ := avg_shift hp (opposite_band hq) hh
  have hw : 0 < 1 - mass Q := by
    apply lt_of_le_of_ne hq'
    intro h
    rw [← h,add_zero,zero_mul] at heq
    exact (mul_pos hp' hδ).not_ge heq
  have hl : 2 * mass P * (1-mass Q) ≤ mass P + (1-mass Q) := by
    linarith only [mul_le_of_le_one_right hp'.le (sub_le_self 1 hq.mass_nn),
      mul_le_of_le_one_left hq' hp.mass_le]
  rw [integral_cross hp (opposite_band hq), ← hmean, ← mul_div_assoc] at heq
  have he' := (le_div_iff₀ (mul_pos ha hh)).mp heq
  have hg : α*δ ≤ cross P (opposite Q) t := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hp' hw) hh)
    linarith only [he',mul_le_mul_of_nonneg_right hl (mul_pos hδ (mul_pos ha hh)).le]
  exact ⟨t,abs_le.mpr hsmall,by linarith only [hg,cross_opposite hp hq t]⟩

end LocalPollard
