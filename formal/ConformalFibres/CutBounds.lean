import ConformalFibres.Exact

/-! A high-dimensional test chart can be specified entirely by the coding
law, the cut estimates and the reference volume of output balls. -/

noncomputable section

namespace ConformalFibres

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

open ProbabilityTheory

theorem relative_norm_bound {r C L V : ℝ≥0∞} {D u : ℝ}
    (hr : 0 < r) (hr' : r < 1) (hu : 0 < u)
    (hC : 0 < C) (hC' : C ≠ ∞) (hL : 0 < L) (hL' : L ≠ ∞)
    (j : ℕ) (hv : V ≤ L * (r ^ D) ^ j) :
    C * (r ^ (-D * u)) ^ j ≤ C * L ^ u / V ^ u := by
  have hf := (hr'.trans ENNReal.one_lt_top).ne
  have hprod : C * L ^ u ≠ 0 :=
    (ENNReal.mul_pos hC.ne' (ENNReal.rpow_pos hL hL').ne').ne'
  have hprod' : C * L ^ u ≠ ∞ :=
    ENNReal.mul_ne_top hC' (ENNReal.rpow_ne_top_of_nonneg hu.le hL')
  rw [ENNReal.le_div_iff_mul_le (Or.inr hprod) (Or.inr hprod')]
  refine (mul_le_mul_right (ENNReal.rpow_le_rpow hv hu.le) _).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hu.le, ← ENNReal.rpow_natCast_mul,
    mul_comm (j : ℝ), ENNReal.rpow_mul_natCast,
    neg_mul, ENNReal.rpow_neg, ENNReal.rpow_mul, ← ENNReal.inv_pow]
  have hs : (r ^ D) ^ u ≠ 0 :=
    (ENNReal.rpow_pos (ENNReal.rpow_pos hr hf)
      (ENNReal.rpow_ne_top_of_ne_zero hr.ne' hf)).ne'
  have hs' : (r ^ D) ^ u ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hu.le
    (ENNReal.rpow_ne_top_of_ne_zero hr.ne' hf)
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel (ENNReal.pow_ne_zero hs j)
    (ENNReal.pow_ne_top hs'), mul_one]

variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [MetricSpace X] [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]

/-- Uniformity is required over all stopped cells for one law and one
observation only. All constants and even exponents may vary with the law. -/
structure CutBounds (P : Measure Ω) (π : Ω → X) (F : X → Y)
    (m : Measure Y) (D : ℝ) where
  p : ℝ
  q : ℝ
  conjugate : p.HolderConjugate q
  continuousObservation : Continuous F
  measurableCode : Measurable π
  onto : Function.Surjective π
  r : ℝ≥0∞
  pos : 0 < r
  small : r < 1
  R : ℕ → ℝ≥0∞
  scales : LogScales r R
  C : ℝ≥0∞
  Cpos : 0 < C
  Cfin : C ≠ ∞
  cuts : ∀ j : ℕ, StopLevel P π F m p (r ^ j) (R j) (C * (r ^ (-D * (1 / q))) ^ j)
  radius : ℕ → ℝ
  shrink : Tendsto radius atTop (𝓝[>] 0)
  diameter : ∀ j i, ∀ y ∈ (F ∘ π) '' (cuts j).cell i,
    (F ∘ π) '' (cuts j).cell i ⊆ closedBall y (radius j)
  L : ℝ≥0∞
  Lpos : 0 < L
  Lfin : L ≠ ∞
  volume : ∀ j y, m (closedBall y (radius j)) ≤ L * (r ^ D) ^ j

namespace CutBounds

variable {P : Measure Ω} {π : Ω → X} {F : X → Y} {m : Measure Y}
  {D : ℝ} (d : CutBounds P π F m D) [IsFiniteMeasure P] [BorelSpace X] [BorelSpace Y]

include d

theorem descendants (y : Y) (hy : y ∈ range F) :
    DescendantsAt m ((P.map π).map F) y := by
  obtain ⟨x, rfl⟩ := hy
  obtain ⟨ω, rfl⟩ := d.onto x
  choose i hi using fun j => (d.cuts j).cover ω
  have hu : 0 < 1 / d.q := div_pos one_pos d.conjugate.symm.pos
  refine ⟨d.p, d.q, d.C * d.L ^ (1 / d.q), d.radius,
    fun j => (d.cuts j).density (i j), d.conjugate,
    ENNReal.mul_ne_top d.Cfin (ENNReal.rpow_ne_top_of_nonneg hu.le d.Lfin),
    d.shrink, ?_⟩
  intro j
  have hc := d.continuousObservation.measurable.comp d.measurableCode
  have hbase := (d.cuts j).normalized (i j)
  have hp := (d.cuts j).pos (i j)
  have hB : (d.cuts j).cell (i j) ⊆
      (F ∘ π) ⁻¹' closedBall (F (π ω)) (d.radius j) :=
    image_subset_iff.mp (d.diameter j _ _ (mem_image_of_mem _ (hi j)))
  refine ⟨(d.cuts j).measurable _, ?_, ?_,
    ((d.cuts j).moment _).trans (relative_norm_bound d.pos d.small hu d.Cpos
      d.Cfin d.Lpos d.Lfin j (d.volume _ _))⟩
  · have hac := (Measure.restrict_le_self (μ := P)
      (s := (d.cuts j).cell (i j))).absolutelyContinuous.map hc
    intro A hA
    rw [Measure.map_map d.continuousObservation.measurable d.measurableCode] at hA
    have h := hac hA
    rw [hbase, Measure.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hp
  · have h := congrArg (fun ν : Measure Y => ν (closedBall (F (π ω)) (d.radius j))) hbase
    dsimp only at h
    rw [Measure.map_apply hc measurableSet_closedBall,
      Measure.restrict_apply (hc measurableSet_closedBall), inter_eq_right.mpr hB,
      Measure.smul_apply, smul_eq_mul] at h
    apply (ENNReal.mul_right_inj hp (measure_ne_top P _)).mp
    rw [mul_one]
    exact h.symm

end CutBounds
end ConformalFibres
