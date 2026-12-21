import CommonStates.Concentration
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A single explicit family

Mix the point mass at a designated state with weight 1/(n+1) of the
uniform law. All state probabilities stay positive at every finite n.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section

namespace CommonStates.Copy

universe v

def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

theorem weight_le (n : ℕ) : weight n ≤ 1 := by
  unfold weight
  exact div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)

theorem weight_limit : Tendsto weight atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

variable {S : Type v} [MeasurableSpace S] [MeasurableEq S] [Fintype S] (s₀ : S)

def mixture (n : ℕ) : Measure S :=
  ENNReal.ofReal (1 - weight n) • Measure.dirac s₀ +
    ENNReal.ofReal (weight n / Fintype.card S) • Measure.count

instance mixture_probability (n : ℕ) : IsProbabilityMeasure (mixture s₀ n) := by
  haveI : Nonempty S := ⟨s₀⟩
  have hcard : 0 < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : (Measure.count (univ : Set S)) = (Fintype.card S : ℝ≥0∞) := by
    simp
  constructor
  unfold mixture
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, hc,
    smul_eq_mul, smul_eq_mul, mul_one, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (div_pos (weight_pos n) hcard).le, div_mul_cancel₀ _ hcard.ne',
    ← ENNReal.ofReal_add (sub_nonneg.mpr (weight_le n)) (weight_pos n).le,
    sub_add_cancel, ENNReal.ofReal_one]

theorem mixture_mass (n : ℕ) (s : S) :
    (mixture s₀ n).real {s} =
      (1 - weight n) * (Measure.dirac s₀).real {s} + weight n / Fintype.card S := by
  haveI : Nonempty S := ⟨s₀⟩
  unfold mixture
  rw [measureReal_add_apply
      (by rw [Measure.smul_apply, smul_eq_mul]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (by rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
          exact ENNReal.ofReal_ne_top),
    measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    count_real_singleton, mul_one, ENNReal.toReal_ofReal (sub_nonneg.mpr (weight_le n)),
    ENNReal.toReal_ofReal (div_nonneg (weight_pos n).le (Nat.cast_nonneg _))]

theorem mixture_pos (n : ℕ) (s : S) : 0 < (mixture s₀ n).real {s} := by
  haveI : Nonempty S := ⟨s₀⟩
  rw [mixture_mass]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr (weight_le n)) measureReal_nonneg)
    (div_pos (weight_pos n) (by exact_mod_cast Fintype.card_pos))

def exampleFamily : SharpFamily (S × S) S ℕ where
  e n := experiment (mixture s₀ n)
  d n := density (mixture s₀ n) (mixture_pos s₀ n)
  pos n s := all_positive (mixture s₀ n) (mixture_pos s₀ n) s (Finset.mem_univ s)
  sharp _ := EventuallyEq.refl _ _

variable [DecidableEq S]

theorem example_concentrates : (exampleFamily s₀).Concentrates atTop s₀ := by
  intro s
  change Tendsto (fun n => (experiment (mixture s₀ n)).mass s) atTop _
  simp_rw [mass, mixture_mass]
  have ht := (((tendsto_const_nhds (x := (1 : ℝ))).sub weight_limit).mul_const
    ((Measure.dirac s₀).real {s})).add (weight_limit.div_const (Fintype.card S : ℝ))
  have hd : (Measure.dirac s₀).real {s} = if s = s₀ then 1 else 0 := by
    rw [measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases h : s = s₀
    · simp [h]
    · simp [h, Ne.symm h]
  simpa only [sub_zero, one_mul, zero_div, add_zero, hd] using ht

theorem example_threshold {s : S} (hs : s ≠ s₀) :
    let a := exampleFamily s₀
    (∀ u : ℝ, 0 < u → u < 2 →
      Tendsto (fun n => ∫ x, |(a.d n).h x - 1| ^ u ∂(a.e n).q) atTop (𝓝 0)) ∧
    (∀ n, (a.d n).energy = Fintype.card S) ∧
    (∀ n, (∫ x, |(a.d n).h x - 1| ^ 2 ∂(a.e n).q) = (Fintype.card S : ℝ) - 1) ∧
    (∀ u : ℝ, 2 < u →
      Tendsto (fun n => ∫ x, (a.d n).h x ^ u ∂(a.e n).q) atTop atTop) ∧
    Tendsto (fun n => ∫ x, (a.d n).h x * Real.log ((a.d n).h x) ∂(a.e n).q) atTop (𝓝 0) := by
  let a := exampleFamily s₀
  have hc := example_concentrates s₀
  exact ⟨fun _ hu hv => a.subcritical hc hu hv, a.exact_energy, a.exact_centered_two,
    fun _ hu => a.supercritical hc hs hu, a.entropy hc⟩

end CommonStates.Copy
