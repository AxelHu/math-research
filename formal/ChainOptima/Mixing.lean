import ChainOptima.Simplex
import ChainOptima.Mixture

/-! Barycentric coordinates for finite measures. All identities
include the boundary of the simplex and zero measures. -/

noncomputable section
namespace ChainOptima

open MeasureTheory Set
open scoped NNReal Classical

variable {α ι : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ}

abbrev blend (μ ν : Measure α) (t : ℝ) :=
  (1-t).toNNReal • μ + t.toNNReal • ν

theorem blend_real (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (ht : t ∈ Icc (0:ℝ) 1) (E : Set α) :
    (blend μ ν t).real E = (1-t) * μ.real E + t * ν.real E := by
  rw [blend,pair_real,Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),Real.coe_toNNReal _ ht.1]

theorem measure_ext_real (h : ∀ E : Set α, μ.real E = ν.real E) : μ = ν := by
  apply Measure.ext
  intro E _
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using congrArg ENNReal.ofReal (h E)

variable [Fintype ι] {S : Finset ι} {a c : ι → ℝ}

abbrev average (μ : ι → Measure α) (a : ι → ℝ) :=
  ∑ i, (a i).toNNReal • μ i

theorem average_real (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (ha : ∀ i, 0 ≤ a i) (E : Set α) :
    (average μ a).real E = ∑ i, a i * (μ i).real E := by
  rw [average,mixture_real]
  exact Finset.sum_congr rfl (fun i _ => by rw [Real.coe_toNNReal _ (ha i)])

theorem average_segment (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (ha : a ∈ face S) (hc : c ∈ face S) (ht : t ∈ Icc (0:ℝ) 1) :
    average μ (segmentPoint a c t) = blend (average μ a) (average μ c) t := by
  apply measure_ext_real
  intro E
  rw [average_real μ (face_segment ha hc ht).1.1,blend_real _ _ ht,
    average_real μ ha.1.1,average_real μ hc.1.1]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by unfold segmentPoint; ring)

theorem average_shift (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (ν : Measure α) [IsFiniteMeasure ν] (hc : c ∈ face S) (ht : t ∈ Icc (0:ℝ) 1) :
    average (fun i => blend ν (μ i) t) c = blend ν (average μ c) t := by
  apply measure_ext_real
  intro E
  rw [average_real _ hc.1.1,blend_real _ _ ht,average_real μ hc.1.1]
  calc
    ∑ i, c i * (blend ν (μ i) t).real E =
        ∑ i, (c i * ((1-t) * ν.real E) + t * (c i * (μ i).real E)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [blend_real _ _ ht]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,hc.1.2,one_mul,← Finset.mul_sum]

theorem average_upper (μ : ι → Measure α) [∀ i, IsFiniteMeasure (μ i)] (ha : a ∈ face S) :
    (average μ a).real univ ≤ ∑ i, (μ i).real univ := by
  rw [average_real μ ha.1.1]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left measureReal_nonneg (mem_Icc_of_mem_stdSimplex ha.1 i).2

end ChainOptima
