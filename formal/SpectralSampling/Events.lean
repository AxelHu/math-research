import SpectralSampling.Atomicity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Conditional expectations without a common spectral list

The event space contains the Borel sets invariant modulo null sets.
All integrals are taken against the original Borel measure.
-/

namespace SpectralSampling
noncomputable section
open MeasureTheory Filter

abbrev events (μ : Measure ℝ) : MeasurableSpace ℝ where
  MeasurableSet' := Stable μ
  measurableSet_empty := ⟨MeasurableSet.empty,EventuallyEq.rfl⟩
  measurableSet_compl _ h := ⟨h.meas.compl,h.same.compl⟩
  measurableSet_iUnion f h := by
    refine ⟨MeasurableSet.iUnion (fun n => (h n).meas), ?_⟩
    have he : ∀ᵐ x ∂μ, ∀ n, (twice x ∈ f n) = (x ∈ f n) :=
      ae_all_iff.mpr (fun n => (h n).same)
    filter_upwards [he] with x hx
    change (twice x ∈ ⋃ n, f n) = (x ∈ ⋃ n, f n)
    simp only [Set.mem_iUnion, hx]

variable {μ : Measure ℝ}

theorem events_le (μ : Measure ℝ) : events μ ≤ (inferInstance : MeasurableSpace ℝ) :=
  fun _ h => Stable.meas h

def project (μ : Measure ℝ) (f : ℝ → ℝ) := μ[f | events μ]

theorem project_meas (μ : Measure ℝ) (f : ℝ → ℝ) :
    Measurable[events μ] (project μ f) := stronglyMeasurable_condExp.measurable

theorem project_int (μ : Measure ℝ) (f : ℝ → ℝ) : Integrable (project μ f) μ :=
  integrable_condExp

theorem project_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ᵐ[μ] project μ f :=
  condExp_nonneg (Eventually.of_forall hf)

theorem event_meas {f : ℝ → ℝ} (hf : Measurable f)
    (ht : ∀ᵐ x ∂μ, f (twice x) = f x) : Measurable[events μ] f := by
  intro B hB
  refine (show Stable μ (f ⁻¹' B) from ⟨hf hB, ?_⟩)
  filter_upwards [ht] with x hx
  change (f (twice x) ∈ B) = (f x ∈ B)
  rw [hx]

theorem event_comparison {a b : ℝ → ℝ} (ma : Measurable[events μ] a)
    (mb : Measurable[events μ] b) (ia : Integrable a μ) (ib : Integrable b μ)
    (ht : ∀ B, Stable μ B → (∫ x in B, a x ∂μ) ≤ ∫ x in B, b x ∂μ) :
    a ≤ᵐ[μ] b := by
  let B := {x | b x < a x}
  have hB : Stable μ B := measurableSet_lt mb ma
  have hn : 0 ≤ᵐ[μ.restrict B] (fun x => a x - b x) := by
    filter_upwards [ae_restrict_mem hB.meas] with x hx
    exact sub_nonneg.mpr (le_of_lt hx)
  have hz : (∫ x in B, a x - b x ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hn)
    rw [integral_sub ia.restrict ib.restrict]
    exact sub_nonpos.mpr (ht B hB)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (ia.restrict.sub ib.restrict)).mp hz
  filter_upwards [(ae_restrict_iff' hB.meas).mp he] with x hx
  by_contra! hlt
  exact (sub_pos.mpr hlt).ne' (hx hlt)

variable [IsFiniteMeasure μ]

theorem project_event {B : Set ℝ} (hB : Stable μ B) {f : ℝ → ℝ} (hf : Integrable f μ) :
    (∫ x in B, project μ f x ∂μ) = ∫ x in B, f x ∂μ :=
  setIntegral_condExp (events_le μ) hf hB

theorem project_mean (μ : Measure ℝ) [IsFiniteMeasure μ] (f : ℝ → ℝ) :
    (∫ x, project μ f x ∂μ) = ∫ x, f x ∂μ :=
  integral_condExp (events_le μ)

theorem project_bound {f : ℝ → ℝ} (hf : Integrable f μ) {C : ℝ} (hb : ∀ x, f x ≤ C) :
    ∀ᵐ x ∂μ, project μ f x ≤ C := by
  have he := condExp_mono (m := events μ) hf (integrable_const C) (Eventually.of_forall hb)
  rw [condExp_const (events_le μ)] at he
  exact he

def distanceEnergy (μ : Measure ℝ) (r : ℕ) :=
  project μ (fun x => ‖displacement r x‖^2)

theorem energy_nonneg (μ : Measure ℝ) (r : ℕ) : 0 ≤ᵐ[μ] distanceEnergy μ r :=
  project_nonneg (fun _ => sq_nonneg _)

theorem energy_bound (h : MeasurePreserving twice μ μ) (r : ℕ) :
    ∀ᵐ x ∂μ, ‖distanceEnergy μ r x‖ ≤ 4 := by
  have hu := project_bound (displacement_square h.measurable r (μ := μ)).sq
    (fun x => pow_le_pow_left₀ (norm_nonneg _) (displacement_norm r x) 2)
  filter_upwards [hu,energy_nonneg μ r] with x hx hz
  rw [Real.norm_of_nonneg hz]
  exact hx.trans_eq (by norm_num)

theorem energy_square_int (h : MeasurePreserving twice μ μ) (r : ℕ) :
    Integrable (fun x => (distanceEnergy μ r x)^2) μ := by
  have hi : Integrable (distanceEnergy μ r) μ := project_int _ _
  simp only [sq]
  exact hi.mul_bdd hi.aestronglyMeasurable (energy_bound h r)

theorem first_le_energy (h : MeasurePreserving twice μ μ) (r : ℕ) :
    project μ (fun x => ‖displacement r x‖) ≤ᵐ[μ] distanceEnergy μ r := by
  refine event_comparison (project_meas _ _) (project_meas _ _)
    (project_int _ _) (project_int _ _) ?_
  intro B hB
  have hi := displacement_square h.measurable r (μ := μ)
  rw [project_event hB hi.integrable.norm, distanceEnergy, project_event hB hi.sq]
  exact chord_reduction (hB.preserves h) r

theorem energy_detects (h : MeasurePreserving twice μ μ) (r : ℕ) :
    ∀ᵐ x ∂μ, distanceEnergy μ r x = 0 → periodic x r := by
  let B := {x | distanceEnergy μ r x = 0}
  have hb : Stable μ B := measurableSet_eq_fun
    (project_meas μ (fun x => ‖displacement r x‖^2)) measurable_const
  have hi := (displacement_square h.measurable r (μ := μ)).sq
  have he : distanceEnergy μ r =ᵐ[μ.restrict B] 0 :=
    (ae_restrict_mem hb.meas).mono (fun _ hx => hx)
  have hz : (∫ x in B, ‖displacement r x‖^2 ∂μ) = 0 :=
    (project_event hb hi).symm.trans ((integral_congr_ae he).trans (integral_zero _ _))
  have hn := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) hi.restrict).mp hz
  filter_upwards [(ae_restrict_iff' hb.meas).mp hn] with x hx
  intro hx0
  apply chord_zero
  rw [← displacement_sq]
  exact hx hx0

end
end SpectralSampling
