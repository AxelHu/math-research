import JointCap.OneMeasure

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

namespace Test

variable {V : Type*} [MeasurableSpace V] {μ : Measure V} {X : Set V} {q : ℝ}

variable (f : Test V)

/-- Delete a low-density tail, allowing arbitrary real cutoffs. -/
def kept (X : Set V) (z : ℝ) := X ∩ {x | exp (-z) ≤ f.val x}

theorem measurable_kept (hX : MeasurableSet X) (z : ℝ) : MeasurableSet (f.kept X z) :=
  hX.inter (measurableSet_le measurable_const f.measurable)

theorem mono_kept {s t : ℝ} (hst : s ≤ t) : f.kept X s ⊆ f.kept X t :=
  fun _ hx => ⟨hx.1, (exp_le_exp.mpr (neg_le_neg hst)).trans hx.2⟩

variable [IsFiniteMeasure μ]

theorem tail_bound (hX : MeasurableSet X) (hpos : ∀ᵐ x ∂μ, 0 < f.val x)
    (hn : Integrable (fun x => f.val x ^ (1 - q)) μ) (hq : 1 < q) (z : ℝ) :
    μ.real (X \ f.kept X z) ≤
      (∫ x, f.val x ^ (1 - q) ∂μ) * exp (-(q - 1) * z) := by
  let S := X \ f.kept X z
  have hs : MeasurableSet S := hX.diff (f.measurable_kept hX z)
  have hle : ∀ᵐ x ∂μ.restrict S, exp ((q - 1) * z) ≤ f.val x ^ (1 - q) := by
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hpos] with x hx hp
    have hl : f.val x ≤ exp (-z) := (lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩).le
    have hpow := Real.rpow_le_rpow_of_nonpos hp hl (sub_nonpos.mpr hq.le)
    rwa [Real.rpow_def_of_pos (exp_pos _), log_exp, show -z * (1-q) = (q-1)*z by ring] at hpow
  have hi := (integral_mono_ae (integrable_const _) hn.integrableOn hle).trans
    (setIntegral_le_integral hn
      (Eventually.of_forall fun x => Real.rpow_nonneg (f.nonneg x) _))
  rw [setIntegral_const, smul_eq_mul] at hi
  rw [neg_mul, exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr hi

theorem kept_bound {A S : Set V} (hs : MeasurableSet S) {z : ℝ}
    (hS : S ⊆ f.kept X z) (hA : MeasurableSet A) :
    μ.real (S ∩ A) ≤ exp z * (∫ x in A, f.val x ∂μ) := by
  have hi := setIntegral_mono_on (integrable_const (exp (-z))) (f.integrable μ).integrableOn
    (hs.inter hA) (fun x hx => (hS hx.1).2)
  rw [setIntegral_const, smul_eq_mul] at hi
  have hj := hi.trans (setIntegral_mono_set (f.integrable μ).integrableOn
    (Eventually.of_forall f.nonneg) (Eventually.of_forall fun _ h => h.2))
  rw [exp_neg, ← div_eq_mul_inv] at hj
  rw [mul_comm]
  exact (div_le_iff₀ (exp_pos z)).mp hj

end Test
end JointCap
