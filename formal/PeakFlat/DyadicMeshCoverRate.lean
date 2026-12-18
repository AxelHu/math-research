import PeakFlat.LacunaryGoodCovers

/-! Power bounds for the genuine mesh covers yield a countable
full-measure union with dyadic mesh covering exponent at most s.
The same data imply a Hausdorff upper bound by actual covers. -/
noncomputable section
namespace PeakFlat.DyadicMeshCoverRate
open MeasureTheory Measure Metric Set Finset Real Filter Topology Module
open PeakFlat.EventualFiniteCovers PeakFlat.EuclideanGrid
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def dyadic (n : ℕ) : ℝ := (1/2:ℝ)^n

theorem dyadic_pos (n : ℕ) : 0<dyadic n := pow_pos (by norm_num) n

theorem dyadic_tends_zero : Tendsto dyadic atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dyadic_tends_zero_from_right : Tendsto dyadic atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨dyadic_tends_zero, Eventually.of_forall dyadic_pos⟩

theorem dyadic_rpow_eq (n : ℕ) (s : ℝ) : (dyadic n)^s=((1/2:ℝ)^s)^n := by
  rw [dyadic,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),mul_comm,Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

omit [MeasurableSpace V] [BorelSpace V] in
theorem mesh_ediam_le {r : ℝ} (hr : 0<r) (z : Addr V) :
    Metric.ediam (mesh r z)≤ENNReal.ofReal (2*distConstant V*r) := by
  apply Metric.ediam_le_iff.mpr
  intro x hx y hy
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hX := mesh_distance hr z x hx
  have hY := mesh_distance hr z y hy
  have H := dist_triangle x (corner r z) y
  rw [dist_comm x (corner r z)] at H
  linarith only [hX,hY,H]

omit [BorelSpace V] in
theorem dyadic_mesh_cover_of_power_bounds (ν : Measure V) [IsProbabilityMeasure ν]
    {C D δ s : ℝ} (_hC : 0<C) (_hD : 0<D) (hδ : 0<δ)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0,∃ A : Finset (Addr V),
      (A.card:ℝ)≤C*r^(-s) ∧ ν.real (finiteCover A (mesh r))ᶜ≤D*r^δ) :
    ∃ N : ℕ,∃ A : ℕ→Finset (Addr V),
      (∀ n,(A n).card≤C*(dyadic (n+N))^(-s)) ∧
      ν (fullCover A (fun n=>mesh (dyadic (n+N))))=1 := by
  have H := dyadic_tends_zero_from_right.eventually h
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  have HH (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  choose A hA hB using HH
  refine ⟨N,A,hA,fullCover_ae ν A (fun n=>mesh (dyadic (n+N))) ?_⟩
  let d := (1/2:ℝ)^δ
  have hd : 0≤d := Real.rpow_nonneg (by norm_num) _
  have hd₁ : d<1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hSum : Summable (fun n : ℕ=>D*(dyadic (n+N))^δ) := by
    simp only [dyadic_rpow_eq]
    exact ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one hd hd₁)).mul_left D
  apply ne_top_of_le_ne_top hSum.tsum_ofReal_ne_top
  refine ENNReal.tsum_le_tsum (fun n=>?_ )
  rw [←ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal (hB n)

theorem full_dyadic_cover_dimH (A : ℕ→Finset (Addr V)) (N : ℕ) {C s : ℝ}
    (_hC : 0<C) (hs : 0≤s) (hA : ∀ n,(A n).card≤C*(dyadic (n+N))^(-s)) :
    dimH (fullCover A (fun n=>mesh (dyadic (n+N))))≤ENNReal.ofReal s := by
  let K := 2*distConstant V
  have hK : 0<K := mul_pos (by norm_num) (distConstant_pos V)
  let x (n : ℕ) := dyadic (n+N)
  let R (n : ℕ) := ENNReal.ofReal (K*x n)
  have hX : Tendsto x atTop (𝓝 0) := dyadic_tends_zero.comp (tendsto_add_atTop_nat N)
  have hR : Tendsto R atTop (𝓝 0) := by
    have H := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hX.const_mul K)
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using H
  let S := fullCover A (fun n=>mesh (x n))
  by_contra! h
  obtain ⟨z,hz,hz'⟩ := exists_between h
  have hzt : z≠⊤ := (hz'.trans_le le_top).ne
  let s' : ℝ≥0 := ⟨z.toReal,ENNReal.toReal_nonneg⟩
  have h's : s<(s':ℝ) := by
    have H := ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hzt |>.mpr hz
    rwa [ENNReal.toReal_ofReal hs] at H
  have hT : Tendsto (fun n : ℕ=>ENNReal.ofReal ((C*K^((s':ℝ)))*(x n)^((s':ℝ)-s))) atTop (𝓝 0) := by
    have H := (Real.continuousAt_rpow_const 0 ((s':ℝ)-s) (Or.inr (sub_nonneg.mpr h's.le))).tendsto.comp hX
    rw [Real.zero_rpow (sub_ne_zero.mpr h's.ne')] at H
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp (H.const_mul (C*K^((s':ℝ))))
  have hDom (n : ℕ) : (↑((A n).card):ℝ≥0∞)*(R n)^((s':ℝ))≤
      ENNReal.ofReal ((C*K^((s':ℝ)))*(x n)^((s':ℝ)-s)) := by
    have hx : 0<x n := dyadic_pos _
    have hrpow : (R n)^((s':ℝ))=ENNReal.ofReal ((K*x n)^((s':ℝ))) :=
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK.le hx.le) s'.2
    have hmul := congrArg (fun t : ℝ≥0∞=>(↑((A n).card):ℝ≥0∞)*t) hrpow
    refine hmul.le.trans ?_
    refine (show (↑((A n).card):ℝ≥0∞)*ENNReal.ofReal ((K*x n)^((s':ℝ)))=
      ENNReal.ofReal (((A n).card:ℝ)*(K*x n)^((s':ℝ))) from by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]).le.trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right (hA n) (Real.rpow_nonneg (mul_nonneg hK.le hx.le) _)).trans_eq ?_
    rw [Real.mul_rpow hK.le hx.le]
    rw [show C*(x n)^(-s)*(K^((s':ℝ))*(x n)^((s':ℝ)))=
      (C*K^((s':ℝ)))*((x n)^((s':ℝ))*(x n)^(-s)) by ring]
    rw [←Real.rpow_add hx,sub_eq_add_neg]
  have hContent : Tendsto (fun n : ℕ=>(↑((A n).card):ℝ≥0∞)*(R n)^((s':ℝ))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT (fun _=>zero_le _) hDom
  have HH := fullCover_dimH_le A (fun n=>mesh (x n)) R hR
    (Eventually.of_forall (fun n z _=>mesh_ediam_le (dyadic_pos _) z)) hContent
  have he : (s':ℝ≥0∞)=z := ENNReal.coe_toNNReal hzt
  rw [he] at HH
  exact (not_le_of_gt hz') HH

#print axioms dyadic_mesh_cover_of_power_bounds
#print axioms full_dyadic_cover_dimH
end PeakFlat.DyadicMeshCoverRate
