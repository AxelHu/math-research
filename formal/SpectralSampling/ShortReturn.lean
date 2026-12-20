import SpectralSampling.Packet

/-!
# A small displacement from one finite packet
-/

namespace SpectralSampling.Waves
noncomputable section
open MeasureTheory Filter Real

variable {μ : Measure ℝ} (s : Waves μ)

def closePhases (m r : ℕ) : Prop :=
  ∀ i < m, ‖unitPhase ((r:ℝ)*s.phase i)-1‖ ≤ 1/(4*√(m:ℝ))

theorem shifted_energy {m r : ℕ} (hc : s.closePhases m r) :
    (∫ x, ‖(s.shifted r).sectionSum m x‖^2 ∂μ) ≤
      1 / (16*(m:ℝ)) * ∫ x, ‖s.sectionSum m x‖^2 ∂μ := by
  rw [(s.shifted r).energy, s.energy, ← integral_const_mul]
  refine integral_mono_ae ((s.shifted r).head_int m) ((s.head_int m).const_mul _) ?_
  filter_upwards [s.shift_term r] with x hx
  change (s.shifted r).head m x ≤ 1 / (16*(m:ℝ)) * s.head m x
  unfold head
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := pow_le_pow_left₀ (norm_nonneg _) (hc i (Finset.mem_range.mp hi)) 2
  rw [div_pow, mul_pow, sq_sqrt (by positivity : (0:ℝ) ≤ m)] at h
  rw [hx, term, mul_comm (s.weight x i)]
  have hd : (4:ℝ)^2 = 16 := by norm_num
  rw [hd, one_pow] at h
  exact mul_le_mul_of_nonneg_right h (s.weight_nonneg x i)

variable [IsFiniteMeasure μ]

theorem displacement_split (m r : ℕ) :
    (∫ x, ‖displacement r x‖^2 ∂μ) ≤
      3 * (∫ x, ‖(s.shifted r).sectionSum m x‖^2 ∂μ) + 6*s.err unitPhase m := by
  have hg := displacement_square s.preserves.measurable r (μ := μ)
  have h := energy_split hg (hg.sub ((s.shifted r).sectionSum_sq m))
  simp only [sub_sub_cancel] at h
  have hn (x : ℝ) : ‖displacement r x - (s.shifted r).sectionSum m x‖ =
      ‖(s.shifted r).sectionSum m x - displacement r x‖ := norm_sub_rev _ _
  simp only [hn] at h
  have hi := s.shift_bound r m
  unfold err at hi ⊢
  linarith

theorem return_integral {m r : ℕ} (hc : s.closePhases m r) :
    (∫ x, ‖displacement r x‖^2 ∂μ) ≤
      3/(16*(m:ℝ)) * ((∫ _x, (3/2:ℝ) ∂μ) + 3*s.err unitPhase m) + 6*s.err unitPhase m := by
  have hs := energy_split (s.sectionSum_sq m) unit_square
  simp only [phase_norm, one_pow] at hs
  have ht : (3/2:ℝ) * (∫ _x, (1:ℝ) ∂μ) = ∫ _x, (3/2:ℝ) ∂μ := by
    rw [← integral_const_mul]
    simp only [mul_one]
  rw [ht, add_comm] at hs
  have hh := (s.shifted_energy hc).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  refine (s.displacement_split m r).trans ?_
  apply add_le_add_left
  rw [show (3:ℝ)/(16*(m:ℝ)) = 3*(1/(16*(m:ℝ))) by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem packet_return {m r : ℕ} (hc : s.closePhases m r) :
    ∀ᵐ x ∂μ, distanceEnergy μ r x ≤
      3/(16*(m:ℝ)) * (3/2 + 3*s.loss m x) + 6*s.loss m x := by
  have hd : Measurable[events μ] (distanceEnergy μ r) := project_meas _ _
  have hi := s.loss_int m
  have im := s.loss_meas m
  let c := (3:ℝ)/(16*(m:ℝ))
  have hu : Integrable (fun x => (3/2:ℝ) + 3*s.loss m x) μ :=
    (integrable_const _).add (hi.const_mul 3)
  refine event_comparison hd
    (((measurable_const.add (im.const_mul 3)).const_mul c).add (im.const_mul 6))
    (project_int _ _) ((hu.const_mul c).add (hi.const_mul 6)) ?_
  intro B hB
  rw [distanceEnergy, project_event hB (displacement_square s.preserves.measurable r).sq,
    integral_add (hu.const_mul _).restrict (hi.const_mul _).restrict, integral_const_mul,
    integral_add (integrable_const _) (hi.const_mul _).restrict, integral_const_mul,
    integral_const_mul, s.loss_event hB m]
  exact (s.restrict hB).return_integral hc

theorem short_return {m : ℕ} (hm : 0 < m) :
    ∃ r, 0 < r ∧ r ≤ periodBudget m ∧ ∀ᵐ x ∂μ,
      (m:ℝ)*s.loss m x < 1/18 → distanceEnergy μ r x ≤ 2/(3*(m:ℝ)) := by
  obtain ⟨r,hr,hL,hc⟩ := phase_return hm s.phase
  refine ⟨r,hr,hL,?_⟩
  filter_upwards [s.packet_return hc,s.loss_nonneg m] with x hx hn
  intro hl
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hs := le_mul_of_one_le_left hn hm'
  have hp : (0:ℝ) < m := by positivity
  apply hx.trans
  field_simp
  linarith

end
end SpectralSampling.Waves
