import SpectralSampling.LocalEnergy

/-!
# Expansion of the difference between two orbit times
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter
open scoped Topology

variable {μ : Measure ℝ}

theorem unit_square [IsFiniteMeasure μ] : Square μ unitPhase :=
  Square.of_bound phase_measurable (fun x => (phase_norm x).le)

theorem displacement_square [IsFiniteMeasure μ] (h : Measurable twice) (r : ℕ) :
    Square μ (displacement r) :=
  Square.of_bound (displacement_measurable h r) (displacement_norm r)

namespace Waves

variable (s : Waves μ)

def shifted (r : ℕ) : Waves μ where
  preserves := s.preserves
  phase := s.phase
  distinct := s.distinct
  coeff i x := s.coeff i (twice^[r] x) - s.coeff i x
  square i := ((s.square i).iterate s.preserves r).sub (s.square i)
  eigen i := by
    filter_upwards [(s.preserves.iterate r).quasiMeasurePreserving.ae (s.eigen i), s.eigen i]
      with x hx hy
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hx, hy, mul_sub]

theorem shift_term (r : ℕ) : ∀ᵐ x ∂μ, ∀ i,
    (s.shifted r).weight x i = term (s.weight x) s.phase r i := by
  have he : ∀ᵐ x ∂μ, ∀ i, s.coeff i (twice^[r] x) =
      unitPhase ((r:ℝ)*s.phase i) * s.coeff i x :=
    ae_all_iff.mpr (fun i => s.coeff_iterate i r)
  filter_upwards [he] with x hx
  intro i
  change ‖s.coeff i (twice^[r] x) - s.coeff i x‖^2 =
    ‖s.coeff i x‖^2 * ‖unitPhase ((r:ℝ)*s.phase i)-1‖^2
  rw [hx, show ∀ z w : ℂ, z*w-w = (z-1)*w by intros; ring, norm_mul, mul_pow, mul_comm]

theorem translated_residual (r m : ℕ) (x : ℝ) :
    (s.shifted r).sectionSum m x - displacement r x =
      (s.sectionSum m (twice^[r] x) - unitPhase (twice^[r] x)) -
      (s.sectionSum m x - unitPhase x) := by
  simp only [sectionSum, shifted, displacement, Finset.sum_sub_distrib]
  ring

variable [IsFiniteMeasure μ]

theorem shift_bound (r m : ℕ) :
    (s.shifted r).err (displacement r) m ≤ 4 * s.err unitPhase m := by
  let f (x : ℝ) := s.sectionSum m x - unitPhase x
  have hf : Square μ f := (s.sectionSum_sq m).sub unit_square
  have hg := hf.iterate s.preserves r
  have ht := integral_iterate s.preserves r (hf.meas.norm.pow_const 2)
  have he := integral_mono (hg.sub hf).sq ((hg.sq.add hf.sq).const_mul 2) (by
    intro x
    simp only [Pi.add_apply]
    nlinarith [norm_sub_le (f (twice^[r] x)) (f x),
      norm_nonneg (f (twice^[r] x) - f x), sq_nonneg (‖f (twice^[r] x)‖ - ‖f x‖)])
  simp only [Pi.add_apply] at he
  rw [integral_const_mul, integral_add hg.sq hf.sq, ht] at he
  unfold err
  simp only [s.translated_residual]
  exact he.trans_eq (show 2*((∫ x, ‖f x‖^2 ∂μ)+(∫ x, ‖f x‖^2 ∂μ)) =
    4 * ∫ x, ‖f x‖^2 ∂μ by ring)

theorem shift_expands (he : s.expands unitPhase) (r : ℕ) :
    (s.shifted r).expands (displacement r) := by
  have h := Filter.Tendsto.const_mul 4 he
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => integral_nonneg (fun x => sq_nonneg _)) (s.shift_bound r)

theorem phase_energy {B : Set ℝ} (hB : Stable μ B) (he : s.expands unitPhase) :
    Tendsto (fun m => ∫ x in B, s.head m x ∂μ) atTop (𝓝 (∫ _x in B, (1:ℝ) ∂μ)) := by
  simpa only [phase_norm, one_pow] using
    s.local_energy hB unit_square (fun x => (phase_norm x).le) he

theorem chord_energy {B : Set ℝ} (hB : Stable μ B) (he : s.expands unitPhase) (r : ℕ) :
    Tendsto (fun m => ∫ x in B, (s.shifted r).head m x ∂μ) atTop
      (𝓝 (∫ x in B, ‖displacement r x‖^2 ∂μ)) :=
  (s.shifted r).local_energy hB (displacement_square s.preserves.measurable r)
    (displacement_norm r) (s.shift_expands he r)

end Waves
end
end SpectralSampling
