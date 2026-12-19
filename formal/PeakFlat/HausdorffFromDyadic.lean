import PeakFlat.DyadicBallPotential
import PeakFlat.HausdorffMeasureFromBall
import PeakFlat.CenterClockExtremizers

/-! A positive set contains a positive subset of bounded dyadic
potential, hence carries a uniform restricted local mass bound. -/
noncomputable section
namespace PeakFlat.HausdorffFromDyadic
open MeasureTheory Measure Metric Filter Topology Set
open PeakFlat.DyadicBallPotential PeakFlat.HausdorffMeasureFromBall
  PeakFlat.CenterClockExtremizers PeakFlat.FourierCollision
open scoped ENNReal NNReal RealInnerProductSpace MeasureTheory
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem positive_level_subset (ν : Measure V) [IsProbabilityMeasure ν] (S : Set V)
    (hS : 0<ν S) (s : ℝ) (hF : ∀ᵐ x ∂ν,potential ν s x<⊤) :
    ∃ (E : Set V) (M : ℝ),0<M ∧ MeasurableSet E ∧ 0<ν (S∩E) ∧
      ∀ x∈E,potential ν s x≤ENNReal.ofReal M := by
  let E (n : ℕ) := {x : V|potential ν s x≤ENNReal.ofReal ((n:ℝ)+1)}
  have hMeas (n : ℕ) : MeasurableSet (E n) :=
    measurableSet_le (potential_measurable ν s) measurable_const
  have hCover : ∀ᵐ x ∂ν,x∈⋃ n,E n := by
    filter_upwards [hF] with x hx
    obtain ⟨n,hn⟩ := exists_nat_ge (potential ν s x).toReal
    refine mem_iUnion.mpr ⟨n,?_⟩
    change potential ν s x≤ENNReal.ofReal ((n:ℝ)+1)
    rw [←ENNReal.ofReal_toReal hx.ne]
    exact ENNReal.ofReal_le_ofReal (hn.trans (le_add_of_nonneg_right zero_le_one))
  have hPos : 0<ν (⋃ n,S∩E n) := by
    have H : S ≤ᵐ[ν] (⋃ n,S∩E n) := hCover.mono (fun x hx hxS=>by
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨n,hxS,hn⟩)
    exact hS.trans_le (measure_mono_ae H)
  obtain ⟨n,hn⟩ : ∃ n,0<ν (S∩E n) := by
    by_contra! N
    exact hPos.ne' (measure_iUnion_null (fun n=>nonpos_iff_eq_zero.mp (N n)))
  exact ⟨E n,(n:ℝ)+1,by positivity,hMeas n,hn,fun _ h=>h⟩

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem dyadic_ball_of_level (ν : Measure V) [IsProbabilityMeasure ν] {s M : ℝ}
    (_hM : 0≤M) (x : V) (hx : potential ν s x≤ENNReal.ofReal M) (n : ℕ) :
    ν (closedBall x (radius n))≤ENNReal.ofReal (M*(radius n)^s) := by
  have H := (ENNReal.le_tsum n (f:=fun j=>ENNReal.ofReal (weight s j)*ν (closedBall x (radius j)))).trans hx
  have hR := Real.rpow_nonneg (radius_pos n).le s
  have hW : 0≤weight s n := Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) _
  have he : ENNReal.ofReal ((radius n)^s)*ENNReal.ofReal (weight s n)=1 := by
    rw [mul_comm,←ENNReal.ofReal_mul hW,weight_radius_cancel,ENNReal.ofReal_one]
  have H' := mul_le_mul_right H (ENNReal.ofReal ((radius n)^s))
  rw [←mul_assoc,he,one_mul,←ENNReal.ofReal_mul hR,mul_comm ((radius n)^s) M] at H'
  exact H'

private theorem radius_eq_half_pow (n : ℕ) : radius n=(1/2:ℝ)^n := by
  unfold radius
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_natCast,one_div,inv_pow]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem small_ball_of_level (ν : Measure V) [IsProbabilityMeasure ν] {s M : ℝ}
    (hs : 0<s) (hM : 0≤M) (x : V) (hx : potential ν s x≤ENNReal.ofReal M)
    (r : ℝ) (hr : 0≤r) (hr₁ : r≤1/2) :
    ν (closedBall x r)≤ENNReal.ofReal (M*(2:ℝ)^s*r^s) := by
  rcases eq_or_lt_of_le hr with rfl|hr
  · have hLim : Tendsto (fun n : ℕ=>M*(radius n)^s) atTop (𝓝 0) := by
      have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)).const_mul (1:ℝ)
      have hPow : Tendsto radius atTop (𝓝 0) := by
        simpa only [←radius_eq_half_pow,one_mul,mul_zero] using H
      have hPow' := (Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).tendsto.comp hPow
      simpa only [Function.comp_apply,Real.zero_rpow hs.ne',mul_zero] using hPow'.const_mul M
    have h : (ν (closedBall x 0)).toReal≤0 := by
      apply ge_of_tendsto hLim
      exact Eventually.of_forall (fun n=>by
        have H := (measure_mono (closedBall_subset_closedBall (radius_pos n).le)).trans
          (dyadic_ball_of_level ν hM x hx n)
        simpa only [ENNReal.toReal_ofReal (mul_nonneg hM (Real.rpow_nonneg (radius_pos n).le s))] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top H)
    rw [Real.zero_rpow hs.ne',mul_zero,ENNReal.ofReal_zero]
    rcases (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h ENNReal.toReal_nonneg) with h₀|hTop
    · exact h₀.le
    · exact (measure_ne_top _ _ hTop).elim
  · have hr₂ : 0<2*r := by positivity
    have hZ : 1≤1/(2*r) := (le_div_iff₀ hr₂).mpr (by linarith)
    obtain ⟨n,hLo,hHi⟩ := select_annulus_clock (r:=1/2) (z:=1/(2*r)) (by norm_num) (by norm_num) hZ
    have hLo' : r≤radius n := by
      rw [radius_eq_half_pow,mul_one_div] at *
      have H := (le_div_iff₀ hr₂).mp hLo
      linarith only [H]
    have hHi' : radius n≤2*r := by
      rw [radius_eq_half_pow,mul_one_div] at *
      have H := (div_le_iff₀ hr₂).mp hHi
      linarith only [H]
    have H := (measure_mono (closedBall_subset_closedBall hLo')).trans (dyadic_ball_of_level ν hM x hx n)
    refine H.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ M*(2*r)^s := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (radius_pos n).le hHi' hs.le) hM
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr.le,←mul_assoc]

theorem dimH_positive_of_difference_cap (ν : Measure V) [IsProbabilityMeasure ν] (S : Set V)
    (hS : 0<ν S) (s : ℝ≥0) {t C : ℝ} (hst : (s:ℝ)<t)
    (hC : 0≤C) (hBall : ∀ r∈Ioc (0:ℝ) 1,
      (differenceLaw ν).real (closedBall (0:V) r)≤C*r^t) :
    (s:ℝ≥0∞)≤dimH S := by
  by_cases hz : s=0
  · simp [hz]
  have hs : (0:ℝ)<s := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hz)
  obtain ⟨E,M,hM,hMeas,hSE,hE⟩ := positive_level_subset ν S hS s
    (dyadic_potential_ae_finite ν hst hC hBall)
  let A := M*(2:ℝ)^(s:ℝ)
  have hA : 0<A := mul_pos hM (Real.rpow_pos_of_pos (by norm_num) _)
  apply local_ball_bound_implies_dimH ν S E hMeas hSE s (C:=ENNReal.ofReal A)
    (ε:=ENNReal.ofReal (1/2)) (ENNReal.ofReal_pos.mpr hA) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr (by norm_num))
  intro x hx r hr
  have hrt : r≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr
  have hr₁ : r.toReal≤1/2 := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/2)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  have H := small_ball_of_level ν hs hM.le x (hE x hx) r.toReal ENNReal.toReal_nonneg hr₁
  rw [←Metric.closedEBall_ofReal ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hrt] at H
  rw [ENNReal.ofReal_mul hA.le,←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg s.coe_nonneg,
    ENNReal.ofReal_toReal hrt] at H
  exact H

#print axioms dimH_positive_of_difference_cap
end PeakFlat.HausdorffFromDyadic
