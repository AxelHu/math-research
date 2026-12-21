import PlanarPins.Gaussian

/-! A continuous trace packet on an arbitrary measured phase space, with nested cutoff products. -/

noncomputable section
open Finset Real MeasureTheory
open scoped Classical

namespace PlanarPins


namespace Trace

/-- For a trace expansion, a point of Ω is a cycle of 2k vertices.
The factors at each level collect all the squared cutoffs on that cycle.
The fixed factors and the distance weights belong to the base. -/
structure Packet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) where
  phase : Ω → ℝ
  phase_meas : Measurable phase
  base : Ω → ℝ
  base_nn : ∀ z, 0 ≤ base z
  base_meas : Measurable base
  base_int : Integrable base μ
  lastLevel : ℕ
  cut : ℕ → Ω → ℝ
  cut_nn : ∀ i z, 0 ≤ cut i z
  cut_le : ∀ i z, cut i z ≤ 1
  cut_meas : ∀ i, Measurable (cut i)

namespace Packet

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (P : Packet μ)

def coeff (j : ℕ) (z : Ω) :=
  P.base z * ∏ i ∈ Finset.Icc j P.lastLevel, P.cut i z

theorem coeff_nn (j : ℕ) (z : Ω) : 0 ≤ P.coeff j z :=
  mul_nonneg (P.base_nn z) (prod_nonneg fun i _ => P.cut_nn i z)

theorem coeff_mono {j k : ℕ} (h : j ≤ k) (z : Ω) : P.coeff j z ≤ P.coeff k z := by
  apply mul_le_mul_of_nonneg_left _ (P.base_nn z)
  exact prod_le_prod_of_subset_of_le_one (Finset.Icc_subset_Icc h le_rfl)
    (fun i _ => P.cut_nn i z) (fun i _ _ => P.cut_le i z)

theorem coeff_meas (j : ℕ) : Measurable (P.coeff j) :=
  P.base_meas.mul (Finset.measurable_fun_prod _ (fun i _ => P.cut_meas i))

theorem coeff_int (j : ℕ) : Integrable (P.coeff j) μ := by
  apply P.base_int.mono' (P.coeff_meas j).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => by
    rw [norm_eq_abs,abs_of_nonneg (P.coeff_nn j z)]
    exact mul_le_of_le_one_right (P.base_nn z)
      (prod_le_one (fun i _ => P.cut_nn i z) (fun i _ => P.cut_le i z))

def signal (j : ℕ) (r : ℝ) := ∫ z, P.coeff j z*wave (P.phase z) r ∂μ
def average (j : ℕ) (U : ℝ) := ∫ r, P.signal j r * gauss U r

theorem at_zero (j : ℕ) : P.signal j 0 = ∫ z, P.coeff j z ∂μ := by
  simp [signal,wave]

theorem wave_meas (j : ℕ) (r : ℝ) :
    Measurable (fun z => P.coeff j z*wave (P.phase z) r) :=
  (P.coeff_meas j).mul ((measurable_const.mul P.phase_meas).mul measurable_const).cos

theorem dominated (j : ℕ) (r : ℝ) (z : Ω) :
    ‖P.coeff j z*wave (P.phase z) r‖ ≤ P.coeff j z := by
  rw [norm_mul,norm_eq_abs,abs_of_nonneg (P.coeff_nn j z),norm_eq_abs]
  exact mul_le_of_le_one_right (P.coeff_nn j z) (abs_cos_le_one _)

theorem wave_int (j : ℕ) (r : ℝ) :
    Integrable (fun z => P.coeff j z*wave (P.phase z) r) μ :=
  (P.coeff_int j).mono' (P.wave_meas j r).aestronglyMeasurable
    (Filter.Eventually.of_forall (P.dominated j r))

theorem continuous (j : ℕ) : Continuous (P.signal j) := by
  refine continuous_of_dominated (F:=fun r z => P.coeff j z*wave (P.phase z) r)
    (fun r => (P.wave_meas j r).aestronglyMeasurable)
    (fun r => Filter.Eventually.of_forall (P.dominated j r)) (P.coeff_int j) ?_
  exact Filter.Eventually.of_forall (fun _ => by unfold wave; fun_prop)

theorem absolute (j : ℕ) (r : ℝ) : |P.signal j r| ≤ P.signal j 0 := by
  rw [P.at_zero,←norm_eq_abs]
  exact norm_integral_le_of_norm_le (P.coeff_int j) (Filter.Eventually.of_forall (P.dominated j r))

theorem signal_int (j : ℕ) {U : ℝ} (hu : 0 < U) :
    Integrable (fun r => P.signal j r*gauss U r) volume :=
  (gauss_integrable hu).bdd_mul (P.continuous j).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun r => (norm_eq_abs _).le.trans (P.absolute j r)))

end Packet
end Trace

end PlanarPins
