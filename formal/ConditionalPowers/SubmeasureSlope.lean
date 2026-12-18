import ConditionalPowers.ConditionalMixtures
import Mathlib.Algebra.Order.Floor.Semiring

/-! Lower local slope for a full conditional law from ball-mass bounds
on its finite submeasures, with no injectivity needed on coding space. -/
namespace ConditionalPowers.SubmeasureSlope
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal
open ConditionalPowers.FibreMeasure

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- Uniform estimates at the manuscript's integer exponential scales
give the estimate at every sufficiently small radius. -/
theorem discrete_ball_bound (ρ ν : Measure X) [IsFiniteMeasure ρ] [IsFiniteMeasure ν]
    (z : X) {C D s : ℝ} (hC : 0 < C) (hs : 0 ≤ s)
    (h : ∀ᶠ n : ℕ in atTop, ν.real (ball z (Real.exp (-(n:ℝ)))) ≤
      D*Real.exp (s*n)*ρ.real (ball z (C*Real.exp (-(n:ℝ)))))
    (hD : 0 ≤ D) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (ball z r) ≤
      D*r^(-s)*ρ.real (ball z ((C*Real.exp 1)*r)) := by
  rw [Filter.eventually_atTop] at h
  obtain ⟨N,hN⟩ := h
  have hLog := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-(N:ℝ)))
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [hLog,hp] with r hr hrp
  let n := ⌊-Real.log r⌋₊
  have hN' : (N:ℝ) ≤ -Real.log r := by linarith
  have hn : N ≤ n := Nat.le_floor hN'
  have h0 : 0 ≤ -Real.log r := (Nat.cast_nonneg N).trans hN'
  have hfloor : (n:ℝ) ≤ -Real.log r := Nat.floor_le h0
  have hfloor' : -Real.log r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hrad : r ≤ Real.exp (-(n:ℝ)) := by
    conv_lhs => rw [←Real.exp_log hrp]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrad' : C*Real.exp (-(n:ℝ)) ≤ (C*Real.exp 1)*r := by
    rw [mul_assoc,← Real.exp_log hrp,←Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hC.le
  have hpow : Real.exp (s*n) ≤ r^(-s) := by
    rw [Real.rpow_def_of_pos hrp]
    apply Real.exp_le_exp.mpr
    simpa only [mul_neg, ← neg_mul, mul_comm s (Real.log r)] using
      mul_le_mul_of_nonneg_left hfloor hs
  calc
    _ ≤ ν.real (ball z (Real.exp (-(n:ℝ)))) := measureReal_mono (ball_subset_ball hrad)
    _ ≤ D*Real.exp (s*n)*ρ.real (ball z (C*Real.exp (-(n:ℝ)))) := hN n hn
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow hD)
      (measureReal_mono (ball_subset_ball hrad')) measureReal_nonneg (by positivity)


/-- Use the one-sided measure comparison supplied by differentiation to
apply the lower-slope estimate directly to the whole conditional measure. -/
theorem ae_lower_from_comparison_and_discrete_bound [SecondCountableTopology X] [BorelSpace X]
    (ρ ν η : Measure X) [IsFiniteMeasure ρ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (hPart : η ≤ ν) {t s C D : ℝ} (hC : 0 < C) (hD : 0 < D) (hs : 0 ≤ s)
    (hSource : ∀ᵐ z ∂η, z ∈ ρ.support ∧ Tendsto (localSlope ρ z) (𝓝[>] 0) (𝓝 t))
    (hComparison : ∀ᵐ z ∂η, ∃ M : ℝ, 0 < M ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ν.real (ball z r) ≤ M*η.real (ball z (2*r)))
    (hBound : ∀ᵐ z ∂η, ∀ᶠ n : ℕ in atTop,
      η.real (ball z (Real.exp (-(n:ℝ)))) ≤
        D*Real.exp (s*n)*ρ.real (ball z (C*Real.exp (-(n:ℝ))))) :
    ∀ᵐ z ∂η, ∀ b<t-s, ∀ᶠ r : ℝ in 𝓝[>] 0, b<localSlope ν z r := by
  have hsu := (Measure.absolutelyContinuous_of_le hPart) (Measure.support_mem_ae (μ:=ν))
  filter_upwards [hSource,hComparison,hBound,hsu] with z hz ⟨M,hM,hcmp⟩ hB hν
  apply SlopeTransfer.lower_slope_of_ball_bound ρ ν hz.1 hν
    (C:=2*C*Real.exp 1) (D:=M*D*(2:ℝ)^(-s)) (by positivity) (by positivity) hz.2
  have hCtn := discrete_ball_bound ρ η z hC hs hB hD.le
  have scale : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_,?_⟩
    · have hB : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [mul_zero] using hB.const_mul 2
    · exact (show ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).mono
        fun r hr => mul_pos (by norm_num) hr
  have hp : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  filter_upwards [hcmp,scale.eventually hCtn,hp] with r hr hr' hpr
  calc
    _ ≤ M*(D*(2*r)^(-s)*ρ.real (ball z ((C*Real.exp 1)*(2*r)))) :=
      hr.trans (mul_le_mul_of_nonneg_left hr' hM.le)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hpr.le,
        show (C*Real.exp 1)*(2*r)=(2*C*Real.exp 1)*r by ring]
      ring

omit [MetricSpace X] in
/-- Almost-everywhere properties on the pushforwards of a countable
full-mass family of address restrictions hold on the full image measure. -/
theorem ae_map_of_restriction_exhaustion {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (G : Ω → X) (hG : Measurable G) (S : ℕ → Set Ω)
    (hCover : ∀ᵐ x ∂μ, x ∈ ⋃ m,S m)
    (p : X → Prop) (h : ∀ m, ∀ᵐ z ∂(μ.restrict (S m)).map G, p z) :
    ∀ᵐ z ∂μ.map G, p z := by
  have hSub : μ ≤ Measure.sum (fun m => μ.restrict (S m)) := by
    simpa only [Measure.restrict_eq_self_of_ae_mem hCover] using
      (Measure.restrict_iUnion_le (μ:=μ) (s:=S))
  have hm := Measure.map_mono hSub hG
  rw [Measure.map_sum hG.aemeasurable] at hm
  exact (Measure.absolutelyContinuous_of_le hm) (Measure.ae_sum_iff.mpr h)

end ConditionalPowers.SubmeasureSlope
