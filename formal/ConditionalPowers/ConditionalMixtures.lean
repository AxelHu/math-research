import ConditionalPowers.RestrictionSlope
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! The exact-dimension argument for summing countably many parts of a
disintegration with a common dimension. The proof differentiates each
part with respect to the total, and is independent of the model. -/

noncomputable section
open MeasureTheory Metric Filter Topology Set Real
open scoped ENNReal

namespace ConditionalPowers.ConditionalMixtures
open FibreMeasure RestrictionSlope

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [HasBesicovitchCovering X]

private theorem part_comparison (η ν : Measure X) [IsFiniteMeasure η] [IsFiniteMeasure ν]
    (h : η ≤ ν) :
    ∀ᵐ z ∂η, ∃ C : ℝ, 0<C ∧ ∀ᶠ r : ℝ in 𝓝[>] 0,
      ν.real (ball z r) ≤ C*η.real (ball z (2*r)) := by
  have ac : η≪ν := Measure.absolutelyContinuous_of_le h
  filter_upwards [ac.ae_le (Besicovitch.ae_tendsto_rnDeriv η ν),
    Measure.rnDeriv_pos ac] with z hz hp
  obtain ⟨t,ht,htr⟩ := exists_between hp
  have tn : t≠0 := ht.ne'
  have ti : t≠∞ := (htr.trans_le le_top).ne
  let c := t⁻¹
  have ci : c≠∞ := ENNReal.inv_ne_top.mpr tn
  refine ⟨c.toReal,ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr ti) ci,?_⟩
  filter_upwards [hz.eventually_const_lt htr,
    (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin)] with r hr hp
  let U := closedBall z r
  let V := ball z (2*r)
  have cmp : ν U ≤ c*η U := by
    by_cases hn : ν U=0
    · rw [hn]; exact zero_le _
    have h' := (ENNReal.le_div_iff_mul_le (Or.inl hn)
      (Or.inl (measure_ne_top ν U))).mp hr.le
    calc
      ν U = c*(t*ν U) := by
        change ν U=t⁻¹*(t*ν U)
        rw [←mul_assoc,ENNReal.inv_mul_cancel tn ti,one_mul]
      _ ≤ _ := mul_le_mul_right h' _
  have hf : c*η V≠∞ := ENNReal.mul_ne_top ci (measure_ne_top _ _)
  have he := ENNReal.toReal_mono hf
    ((measure_mono (ball_subset_closedBall : ball z r⊆U)).trans
    (cmp.trans (mul_le_mul_right (measure_mono (closedBall_subset_ball (show r<2*r by linarith))) _)))
  simpa only [measureReal_def,ENNReal.toReal_mul] using he

/-- A finite measure dominating a finite exact-dimensional part has the
same local dimension almost everywhere for that part. -/
theorem ae_exact_on_part (η ν : Measure X) [IsFiniteMeasure η] [IsFiniteMeasure ν] {d : ℝ}
    (h : η≤ν) (he : exactLocal η d) :
    ∀ᵐ z ∂η, Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 d) := by
  filter_upwards [part_comparison η ν h,he,Measure.support_mem_ae (μ:=η)] with z
    ⟨C,HC,hcmp⟩ hz hsu
  have nsu : z∈ν.support := by
    rw [Measure.mem_support_iff_forall] at hsu ⊢
    exact fun U hU => (hsu U hU).trans_le (h U)
  have rpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have rsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, r<1 :=
    (gt_mem_nhds zero_lt_one : Iio (1:ℝ)∈𝓝 0).filter_mono nhdsWithin_le_nhds
  have hin (r : ℝ) (hr : 0<r) : 0<η.real (ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hsu _ (ball_mem_nhds _ hr)).ne'
      (measure_ne_top _ _)
  have hnu (r : ℝ) (hr : 0<r) : 0<ν.real (ball z r) :=
    ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp nsu _ (ball_mem_nhds _ hr)).ne'
      (measure_ne_top _ _)
  have scale : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ⟨by simpa only [mul_zero] using hh.const_mul (2:ℝ),?_⟩
    exact rpos.mono fun r hr => by show 0<2*r; linarith
  refine tendsto_order.2 ⟨?_, ?_⟩
  · apply lower_from_eventual_power ν nsu
    intro b hb
    obtain ⟨b',hb',hbd⟩ := exists_between hb
    have hdec : Tendsto (fun r : ℝ => C*2^b'*r^(b'-b)) (𝓝[>] 0) (𝓝 0) := by
      have hh : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have h₁ := hh.rpow_const (.inr (sub_nonneg.mpr hb'.le))
      rw [zero_rpow (sub_pos.mpr hb').ne'] at h₁
      simpa only [mul_zero] using h₁.const_mul (C*2^b')
    have r2small := (scale.mono_right nhdsWithin_le_nhds).eventually_lt_const
      (zero_lt_one : (0:ℝ)<1)
    filter_upwards [hcmp,scale (hz.eventually_const_lt hbd),rpos,r2small,hdec.eventually_lt_const zero_lt_one]
      with r hc hsl hr hsm hpow
    have r2p : 0<2*r := by linarith
    change b'<localSlope η z (2*r) at hsl
    rw [localSlope,lt_div_iff_of_neg (log_neg r2p hsm)] at hsl
    have hη : η.real (ball z (2*r)) ≤ (2*r)^b' := by
      rw [←log_le_log_iff (hin _ r2p) (rpow_pos_of_pos r2p _),log_rpow r2p]
      exact hsl.le
    refine hc.trans ((mul_le_mul_of_nonneg_left hη HC.le).trans ?_)
    rw [mul_rpow (by norm_num) hr.le]
    have e : r^b'=r^(b'-b)*r^b := by rw [←rpow_add hr]; congr 1; ring
    rw [e,←mul_assoc,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right hpow.le (rpow_nonneg hr.le _)).trans_eq (one_mul _)
  · intro b hb
    filter_upwards [hz.eventually_lt_const hb,rpos,rsmall] with r hpiece hr hs
    have mass : η.real (ball z r)≤ν.real (ball z r) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (h _)
    have lg := (log_le_log_iff (hin _ hr) (hnu _ hr)).mpr mass
    have hsl : localSlope ν z r≤localSlope η z r := by
      unfold localSlope
      have hn := log_neg hr hs
      rw [div_le_iff_of_neg hn,div_mul_cancel₀ _ hn.ne]
      exact lg
    exact hsl.trans_lt hpiece

/-- A countable finite sum of finite exact-dimensional measures of the
same dimension is exact dimensional of that dimension. In disintegration
one can apply this pointwise to the finite, weighted countable conditional
laws from the separate pieces. -/
theorem exactLocal_sum {I : Type*} [Countable I] (η : I→Measure X)
    [∀ i, IsFiniteMeasure (η i)] [IsFiniteMeasure (Measure.sum η)] {d : ℝ}
    (h : ∀ i, exactLocal (η i) d) : exactLocal (Measure.sum η) d := by
  rw [exactLocal,Measure.ae_sum_iff]
  exact fun i => ae_exact_on_part (η i) (Measure.sum η) (Measure.le_sum η i) (h i)


omit [BorelSpace X] [HasBesicovitchCovering X] in
/-- Positive finite weights do not change the actual ball local dimension. -/
theorem exactLocal_smul (η : Measure X) [IsFiniteMeasure η] {d : ℝ} (h : exactLocal η d)
    {c : ℝ≥0∞} (cn : c≠0) (ci : c≠∞) : exactLocal (c • η) d := by
  rw [exactLocal]
  apply (Measure.smul_absolutelyContinuous (μ:=η) (c:=c)).ae_le
  filter_upwards [h,Measure.support_mem_ae (μ:=η)] with z hz hsu
  have ln : Tendsto Real.log (𝓝[>] (0:ℝ)) atBot :=
    Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ (by
      intro r hr
      have e : 0<r := hr
      exact e.ne'))
  have decay : Tendsto (fun r : ℝ => Real.log c.toReal * (Real.log r)⁻¹)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atBot_zero.comp ln).const_mul (Real.log c.toReal)
  have eq : (localSlope (c • η) z) =ᶠ[𝓝[>] 0]
      fun r => localSlope η z r + Real.log c.toReal * (Real.log r)⁻¹ := by
    filter_upwards [(show ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r from self_mem_nhdsWithin)] with r hr
    have hp : 0<η.real (ball z r) :=
      ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hsu _ (ball_mem_nhds _ hr)).ne'
        (measure_ne_top _ _)
    unfold localSlope
    rw [show (c • η).real (ball z r) = c.toReal*η.real (ball z r) by
      simp only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]]
    rw [Real.log_mul (ENNReal.toReal_pos cn ci).ne' hp.ne',add_div,div_eq_mul_inv,
      add_comm]
  exact (by simpa only [add_zero] using hz.add decay : Tendsto _ _ _).congr' eq.symm

/-- Positive weighted mixtures, in particular when the summands carry
the same conditional dimensions but different posterior weights. -/
theorem exactLocal_weighted_sum {I : Type*} [Countable I] (η : I→Measure X) (w : I→ℝ≥0∞)
    [∀ i, IsFiniteMeasure (η i)] [IsFiniteMeasure (Measure.sum fun i => w i • η i)] {d : ℝ}
    (hw : ∀ i, w i ≠ 0 ∧ w i ≠ ∞)
    (h : ∀ i, exactLocal (η i) d) : exactLocal (Measure.sum fun i => w i • η i) d := by
  letI (i : I) : IsFiniteMeasure (w i • η i) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (hw i).2.lt_top (measure_lt_top _ _)⟩
  exact exactLocal_sum (fun i => w i • η i) fun i => exactLocal_smul _ (h i) (hw i).1 (hw i).2

end ConditionalPowers.ConditionalMixtures
