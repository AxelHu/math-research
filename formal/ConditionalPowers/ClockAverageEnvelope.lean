import ConditionalPowers.ClockCoupling
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Quantitative averaging for coupled clock samples. Each arm
contributes at most one window per plausible renewal boundary;
after integration the bad-clock fraction is uniform in time. -/
noncomputable section
namespace ConditionalPowers.ClockAverageEnvelope
open MeasureTheory Measure Set Filter Topology Finset OrdinaryStop ClockCoupling
open scoped ENNReal

variable {I : Type*} [Fintype I] {A : I→Type*}

def badTimes (d : ∀ i,A i→ℝ) (z : ∀ i,ℕ→A i) (a b : I→ℝ) (N : ℕ) : Set ℝ :=
  ⋃ i, ⋃ k∈Finset.range (N+1), boundaryWindow (d i) (z i) (a i) (b i) k

omit [Fintype I] in
theorem badTimes_measurable [Countable I] (d : ∀ i,A i→ℝ) (z : ∀ i,ℕ→A i)
    (a b : I→ℝ) (N : ℕ) : MeasurableSet (badTimes d z a b N) :=
  MeasurableSet.iUnion fun _=>MeasurableSet.biUnion (Finset.range (N+1)).countable_toSet
    fun _ _=>measurableSet_Icc

omit [Fintype I] in
theorem synchronized_of_not_bad (d : ∀ i,A i→ℝ) (z : ∀ i,ℕ→A i)
    (a b : I→ℝ) (N : ℕ) (t : ℝ)
    (hA : ∀ i (y : ℕ→A i),t-a i≤elapsed (d i) y N)
    (hB : ∀ i (y : ℕ→A i),t-b i≤elapsed (d i) y N)
    (hGood : t∉badTimes d z a b N) (i : I) :
    cutIndex (d i) (t-a i) N (hA i) (z i)=cutIndex (d i) (t-b i) N (hB i) (z i) := by
  by_contra H
  obtain ⟨k,hk,hT⟩ := mismatch_in_boundary (d i) (z i) (a i) (b i) t N (hA i) (hB i) H
  exact hGood (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk),hT⟩⟩⟩)

theorem badTimes_volume (d : ∀ i,A i→ℝ) (z : ∀ i,ℕ→A i)
    (a b : I→ℝ) (N : ℕ) :
    volume (badTimes d z a b N) ≤ ENNReal.ofReal ((N+1:ℕ)*(∑ i,|a i-b i|)) := by
  unfold badTimes
  calc
    _ ≤ ∑ i,volume (⋃ k∈Finset.range (N+1),boundaryWindow (d i) (z i) (a i) (b i) k) :=
      measure_iUnion_fintype_le volume _
    _ ≤ ∑ i, ∑ k∈Finset.range (N+1), volume (boundaryWindow (d i) (z i) (a i) (b i) k) :=
      Finset.sum_le_sum (fun _ _=>measure_biUnion_finset_le _ _)
    _ = _ := by
      simp only [boundary_volume,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [←Finset.mul_sum,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun _ _=>abs_nonneg _)]

omit [Fintype I] in
theorem clock_horizon_with_linear_bound {T δ : ℝ} (hT : 1≤T) (hδ : 0<δ)
    (d : ∀ i,A i→ℝ) (hd : ∀ i b,δ≤d i b) :
    ∃ N : ℕ, (∀ (t a : ℝ),t≤T → 0≤a → ∀ i (z : ℕ→A i),t-a≤elapsed (d i) z N)
      ∧ ((N+1:ℕ):ℝ)≤(δ⁻¹+2)*T := by
  let N := ⌈T/δ⌉₊
  have hT0 : 0≤T := by linarith only [hT]
  have hN : T/δ≤(N:ℝ) := Nat.le_ceil _
  have hN' : (N:ℝ)<T/δ+1 := Nat.ceil_lt_add_one (div_nonneg hT0 hδ.le)
  refine ⟨N,fun t a ht ha i z=>?_ ,?_⟩
  · exact (show t-a≤T by linarith only [ht,ha]).trans
      (((div_le_iff₀ hδ).mp hN).trans (elapsed_lower (d i) z N δ (hd i)))
  · rw [Nat.cast_add,Nat.cast_one,add_mul,←div_eq_inv_mul]
    linarith only [hN',hT]

/-- The analytic envelope in the real-time coupling argument:
the bad-event cost is its actual measure rather than an a.e.
pointwise bound on the whole interval. -/
theorem integral_difference_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (E : Set X) (hE : MeasurableSet E)
    (f g : X→ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    {C ε : ℝ} (hε : 0≤ε)
    (hB : ∀ x,‖f x-g x‖≤C) (hG : ∀ x∉E,‖f x-g x‖≤ε) :
    |(∫ x,f x ∂μ)-(∫ x,g x ∂μ)|≤ε*μ.real univ+C*μ.real E := by
  have hind : Integrable (E.indicator fun _ : X=>C) μ := (integrable_const C).indicator hE
  rw [←integral_sub hf hg,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x, ε+E.indicator (fun _=>C) x ∂μ := by
      apply integral_mono (hf.sub hg).norm ((integrable_const ε).add hind)
      intro x
      change ‖f x-g x‖≤ε+E.indicator (fun _=>C) x
      by_cases hx : x∈E
      · rw [Set.indicator_of_mem hx]
        linarith only [hB x,hε]
      · rw [Set.indicator_of_notMem hx,add_zero]
        exact hG x hx
    _ = ε*μ.real univ+C*μ.real E := by
      rw [integral_add (integrable_const ε) hind,integral_indicator hE,
        integral_const,setIntegral_const]
      simp only [smul_eq_mul,mul_comm]


/-- Uniform cost per unit time when the good portion of each
common-letter trajectory has observable error at most epsilon. -/
theorem averaging_with_clock_mismatches (d : ∀ i,A i→ℝ) (z : ∀ i,ℕ→A i)
    (a b : I→ℝ) (N : ℕ) {T L C ε : ℝ} (hT : 0<T) (hL : ((N+1:ℕ):ℝ)≤L*T)
    (hε : 0≤ε) (hC : 0≤C) (f g : ℝ→ℝ)
    (hf : IntegrableOn f (Icc 0 T)) (hg : IntegrableOn g (Icc 0 T))
    (hB : ∀ r,‖f r-g r‖≤C)
    (hG : ∀ r∉badTimes d z a b N,‖f r-g r‖≤ε) :
    |(∫ r in Icc 0 T,f r)-(∫ r in Icc 0 T,g r)|/T ≤ ε+C*L*(∑ i,|a i-b i|) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hu : μ univ=volume (Icc 0 T) := by simp only [μ,Measure.restrict_apply_univ]
  letI : IsFiniteMeasure μ := ⟨by
    rw [hu,Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  let S := badTimes d z a b N
  have hS : MeasurableSet S := badTimes_measurable d z a b N
  have hMass : μ.real univ=T := by
    rw [measureReal_def,hu,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le]
  have hs : 0≤∑ i,|a i-b i| := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hM : μ.real S≤((N+1:ℕ):ℝ)*(∑ i,|a i-b i|) := by
    rw [measureReal_def]
    have H₀ : μ S≤volume S := Measure.restrict_le_self S
    have HH := H₀.trans (badTimes_volume d z a b N)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top HH).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg (α:=ℝ) _) hs))
  have H := integral_difference_bound μ S hS f g hf hg hε hB hG
  rw [hMass] at H
  apply (div_le_iff₀ hT).mpr
  refine H.trans ?_
  have HH := mul_le_mul_of_nonneg_left
    (hM.trans (mul_le_mul_of_nonneg_right hL hs)) hC
  linarith only [HH,show (ε+C*L*(∑ i,|a i-b i|))*T=
    ε*T+C*((L*T)*(∑ i,|a i-b i|)) by ring]

#print axioms synchronized_of_not_bad
#print axioms badTimes_volume
#print axioms clock_horizon_with_linear_bound
#print axioms integral_difference_bound
#print axioms averaging_with_clock_mismatches
end ConditionalPowers.ClockAverageEnvelope
