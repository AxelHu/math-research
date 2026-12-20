import SpectralSampling.PeriodicMass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Stationary tests and the chord inequality for doubling

We work on real representatives. All restrictions below use invariant
events modulo null sets, so that no ergodic decomposition is needed.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

def twice (x : ℝ) := Int.fract (2*x)

theorem phase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x * unitPhase y := by
  unfold unitPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_multiple (x : ℝ) (n : ℕ) : unitPhase ((n:ℝ)*x) = unitPhase x ^ n := by
  unfold unitPhase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by
  unfold unitPhase
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem phase_measurable : Measurable unitPhase := by
  unfold unitPhase
  exact Continuous.measurable (by fun_prop)

theorem phase_twice (x : ℝ) : unitPhase (twice x) = unitPhase x ^ 2 := by
  have h := unitPhase_sub_fract (x+x) 0
  rw [sub_zero, Int.fract_zero, sub_zero, phase_add, ← sq, ← two_mul] at h
  exact h.symm

theorem phase_iterate (x : ℝ) (r : ℕ) :
    unitPhase (twice^[r] x) = unitPhase ((2:ℝ)^r*x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', phase_twice, ih, sq, ← phase_add]
    congr 1
    ring

def displacement (r : ℕ) (x : ℝ) := unitPhase (twice^[r] x) - unitPhase x

theorem displacement_norm (r : ℕ) (x : ℝ) : ‖displacement r x‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [phase_norm, phase_norm]
  norm_num

theorem displacement_sq (r : ℕ) (x : ℝ) : ‖displacement r x‖^2 = chord r x := by
  unfold displacement chord
  have hn (z : ℂ) : ‖z‖ = ‖z * unitPhase x‖ := by rw [norm_mul, phase_norm, mul_one]
  rw [phase_iterate, hn (unitPhase (((2:ℝ)^r-1)*x) - 1), sub_mul _ (1:ℂ), one_mul, ← phase_add, show ((2:ℝ)^r-1)*x+x =
      (2:ℝ)^r*x by ring]

theorem chord_step {z w : ℂ} (hz : ‖z‖ = 1) :
    2 * ‖z - w‖ ≤ ‖z^2 - w^2‖ + ‖z - w‖^2 := by
  have h := norm_add_le (z+w) (z-w)
  rw [show z+w+(z-w) = (2:ℂ)*z by ring, norm_mul, hz, Complex.norm_ofNat] at h
  rw [sq_sub_sq, norm_mul]
  nlinarith [mul_le_mul_of_nonneg_right h (norm_nonneg (z-w))]

theorem displacement_step (r : ℕ) (x : ℝ) :
    2 * ‖displacement r x‖ ≤ ‖displacement r (twice x)‖ + ‖displacement r x‖^2 := by
  unfold displacement
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', phase_twice, phase_twice]
  exact chord_step (phase_norm _)

variable {μ : Measure ℝ}

/-- A measurable invariant event, with invariance only almost everywhere. -/
structure Stable (μ : Measure ℝ) (B : Set ℝ) : Prop where
  meas : MeasurableSet B
  same : twice ⁻¹' B =ᵐ[μ] B

theorem Stable.preserves {B : Set ℝ} (hB : Stable μ B) (h : MeasurePreserving twice μ μ) :
    MeasurePreserving twice (μ.restrict B) (μ.restrict B) := by
  refine ⟨h.measurable, ?_⟩
  have hr := Measure.restrict_map (μ := μ) h.measurable hB.meas
  rw [h.map_eq, Measure.restrict_congr_set hB.same] at hr
  exact hr.symm

theorem stable_univ (μ : Measure ℝ) : Stable μ Set.univ :=
  ⟨MeasurableSet.univ, EventuallyEq.rfl⟩

theorem stable_comparison {a b : ℝ → ℝ} (ma : Measurable a) (mb : Measurable b)
    (ia : Integrable a μ) (ib : Integrable b μ)
    (ha : ∀ᵐ x ∂μ, a (twice x) = a x) (hb : ∀ᵐ x ∂μ, b (twice x) = b x)
    (ht : ∀ B, Stable μ B → (∫ x in B, a x ∂μ) ≤ ∫ x in B, b x ∂μ) :
    a ≤ᵐ[μ] b := by
  let B := {x | b x < a x}
  have hB : Stable μ B := by
    refine ⟨measurableSet_lt mb ma, ?_⟩
    filter_upwards [ha,hb] with x hx hy
    change (b (twice x) < a (twice x)) = (b x < a x)
    rw [hx,hy]
  have hn : 0 ≤ᵐ[μ.restrict B] (fun x => a x - b x) := by
    filter_upwards [ae_restrict_mem hB.meas] with x hx
    exact sub_nonneg.mpr (le_of_lt hx)
  have hi := (ia.restrict (s := B)).sub ib.restrict
  have hz : (∫ x in B, a x - b x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub ia.restrict ib.restrict]
    exact sub_nonpos.mpr (ht B hB)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hz
  filter_upwards [(ae_restrict_iff' hB.meas).mp he] with x hx
  by_contra! hlt
  exact (sub_pos.mpr hlt).ne' (hx hlt)

theorem integral_iterate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    (h : MeasurePreserving twice μ μ) (r : ℕ) {f : ℝ → V} (hf : Measurable f) :
    (∫ x, f (twice^[r] x) ∂μ) = ∫ x, f x ∂μ := by
  rw [← integral_map (h.iterate r).measurable.aemeasurable hf.aestronglyMeasurable,
    (h.iterate r).map_eq]

theorem displacement_measurable (h : Measurable twice) (r : ℕ) :
    Measurable (displacement r) :=
  (phase_measurable.comp (h.iterate r)).sub phase_measurable

theorem bounded_integrable {V : Type*} [NormedAddCommGroup V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    [IsFiniteMeasure μ] {f : ℝ → V} (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

/-- The averaged first power costs no more than the second. -/
theorem chord_reduction [IsFiniteMeasure μ] (h : MeasurePreserving twice μ μ) (r : ℕ) :
    (∫ x, ‖displacement r x‖ ∂μ) ≤ ∫ x, ‖displacement r x‖^2 ∂μ := by
  have hm := (displacement_measurable h.measurable r).norm
  have hi := (bounded_integrable (displacement_measurable h.measurable r)
    (displacement_norm r) (μ := μ)).norm
  have ht : Integrable (fun x => ‖displacement r (twice x)‖) μ :=
    (bounded_integrable ((displacement_measurable h.measurable r).comp h.measurable)
      (fun x => displacement_norm r (twice x)) (μ := μ)).norm
  have hs : Integrable (fun x => ‖displacement r x‖^2) μ := by
    apply bounded_integrable (hm.pow_const 2) (C := 2^2)
    intro x
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (displacement_norm r x) _
  have he := integral_mono (hi.const_mul 2) (ht.add hs) (displacement_step r)
  simp only [Pi.add_apply] at he
  have hg : (∫ x, ‖displacement r (twice x)‖ ∂μ) = ∫ x, ‖displacement r x‖ ∂μ :=
    integral_iterate h 1 hm
  rw [integral_const_mul, integral_add ht hs, hg] at he
  linarith

end
end SpectralSampling
