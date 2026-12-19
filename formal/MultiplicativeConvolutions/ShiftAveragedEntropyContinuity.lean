import MultiplicativeConvolutions.FiniteGridObservationEntropy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual finite shifted-grid entropy is stable under pointwise
convergence of the observation maps after averaging over independent
atomless shifts. The proof applies dominated convergence to the
probability of each grid word, and then to total Shannon entropy. -/
noncomputable section
namespace MultiplicativeConvolutions.ShiftAveragedEntropyContinuity

open Filter MeasureTheory Set Topology
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyComparison
open MultiplicativeConvolutions.FiniteGridObservationEntropy
open MultiplicativeConvolutions.ShiftedGridBoundary
open scoped Classical BigOperators ENNReal
variable {X A I : Type*} [MeasurableSpace X] [MeasurableSpace A]
  [Fintype A] [MeasurableSingletonClass A] [Fintype I]

omit [Fintype A] in
theorem obsWeight_tendsto_of_ae_eventual (Q : Measure X) [IsProbabilityMeasure Q]
    (label : ℕ→X→A) (L : X→A) (hlabel : ∀ n,Measurable (label n)) (hL : Measurable L)
    (he : ∀ᵐ x ∂Q,∀ᶠ n in atTop,label n x=L x) (a : A) :
    Tendsto (fun n=>obsWeight Q (label n) a) atTop (𝓝 (obsWeight Q L a)) := by
  have eq (g : X→A) (hg : Measurable g) :
      (∫ x,(g ⁻¹' {a}).indicator (fun _=> (1:ℝ)) x ∂Q)=obsWeight Q g a := by
    rw [integral_indicator_const _ (hg (measurableSet_singleton _)),smul_eq_mul,mul_one]
    rfl
  simp_rw [←eq _ (hlabel _)]
  rw [←eq L hL]
  apply tendsto_integral_of_dominated_convergence (fun _=>1)
  · intro n
    exact (measurable_const.indicator (hlabel n (measurableSet_singleton _))).aestronglyMeasurable
  · exact integrable_const 1
  · intro n
    exact Filter.Eventually.of_forall fun x=>by simp [Set.indicator_apply]; split <;> norm_num
  · filter_upwards [he] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with n hn
    simp [Set.indicator_apply,hn]

theorem obsEntropy_tendsto_of_ae_eventual (Q : Measure X) [IsProbabilityMeasure Q]
    (label : ℕ→X→A) (L : X→A) (hlabel : ∀ n,Measurable (label n)) (hL : Measurable L)
    (he : ∀ᵐ x ∂Q,∀ᶠ n in atTop,label n x=L x) :
    Tendsto (fun n=>obsEntropy Q (label n)) atTop (𝓝 (obsEntropy Q L)) := by
  unfold obsEntropy entropy
  apply tendsto_finset_sum
  intro a _
  have hh : Tendsto Real.negMulLog (𝓝 (obsWeight Q L a))
      (𝓝 (Real.negMulLog (obsWeight Q L a))) := Real.continuous_negMulLog.continuousAt
  exact hh.comp (obsWeight_tendsto_of_ae_eventual Q label L hlabel hL he a)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem obsEntropy_nonnegative (Q : Measure X) [IsProbabilityMeasure Q] (label : X→A) :
    0≤obsEntropy Q label := by
  unfold obsEntropy entropy
  apply Finset.sum_nonneg
  intro a _
  exact entropyTerm_nonneg ENNReal.toReal_nonneg
    ((ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := Q) (s := label ⁻¹' {a}))).trans_eq ENNReal.toReal_one)

theorem ae_shift_floor_regular_actual (ρ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ρ i)]
    [∀ i,NoAtoms (ρ i)] (u : I→ℝ) :
    ∀ᵐ ξ ∂Measure.pi ρ,∀ i : I,∀ k : ℤ,u i+ξ i≠(k:ℝ) := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval ρ i).quasiMeasurePreserving.ae (ae_shift_avoids_integer (u i) (ρ i))

theorem joint_ae_shift_floor_regular (Q : Measure X) [IsProbabilityMeasure Q]
    (ρ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ρ i)] [∀ i,NoAtoms (ρ i)]
    (u : X→I→ℝ) (hu : Measurable u) :
    ∀ᵐ ξ ∂Measure.pi ρ,∀ᵐ x ∂Q,∀ i : I,∀ k : ℤ,u x i+ξ i≠(k:ℝ) := by
  have hm : MeasurableSet {z : X×(I→ℝ) | ∀ i : I,∀ k : ℤ,u z.1 i+z.2 i≠(k:ℝ)} := by
    rw [show {z : X×(I→ℝ) | ∀ i : I,∀ k : ℤ,u z.1 i+z.2 i≠(k:ℝ)}=
      ⋂ i : I,⋂ k : ℤ,{z | u z.1 i+z.2 i≠(k:ℝ)} by ext z; simp]
    exact MeasurableSet.iInter fun i=>MeasurableSet.iInter fun k=>
      (measurableSet_eq_fun (((measurable_pi_apply i).comp (hu.comp measurable_fst)).add
        ((measurable_pi_apply i).comp measurable_snd)) measurable_const).compl
  exact (Measure.ae_ae_comm (μ:=Q) (ν:=Measure.pi ρ) hm).mp (Filter.Eventually.of_forall fun x=>ae_shift_floor_regular_actual ρ (u x))

set_option maxHeartbeats 1500000 in
theorem shifted_entropy_tendsto (Q : Measure X) [IsProbabilityMeasure Q]
    (ρ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (ρ i)] [∀ i,NoAtoms (ρ i)]
    (K : ℕ) (u : ℕ→X→I→ℝ) (U : X→I→ℝ)
    (hu : ∀ n,Measurable (u n)) (hU : Measurable U)
    (hlim : ∀ᵐ x ∂Q,Tendsto (fun n=>u n x) atTop (𝓝 (U x))) :
    Tendsto (fun n=>∫ ξ,obsEntropy Q (fun x=>floorWord K (u n x+ξ)) ∂Measure.pi ρ)
      atTop (𝓝 (∫ ξ,obsEntropy Q (fun x=>floorWord K (U x+ξ)) ∂Measure.pi ρ)) := by
  let H (V : X→I→ℝ) (ξ : I→ℝ) := obsEntropy Q (fun x=>floorWord K (V x+ξ))
  have hM (V : X→I→ℝ) (hV : Measurable V) : Measurable (H V) := by
    let Label (q : (I→ℝ)×X) : GridWord I K := floorWord K (V q.2+q.1)
    have hP : Measurable (fun q : (I→ℝ)×X=>V q.2+q.1) :=
      (hV.comp measurable_snd).add measurable_fst
    have hLabel : Measurable Label := (measurable_floorWord K).comp hP
    exact measurable_parametric_obsEntropy (A:=GridWord I K) (Θ:=I→ℝ) Q Label hLabel
  change Tendsto (fun n=>∫ ξ,H (u n) ξ ∂Measure.pi ρ) atTop (𝓝 (∫ ξ,H U ξ ∂Measure.pi ρ))
  apply tendsto_integral_of_dominated_convergence (fun _=>Real.log (Fintype.card (GridWord I K)))
  · exact fun n=>(hM (u n) (hu n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact Filter.Eventually.of_forall fun ξ=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (obsEntropy_nonnegative _ _)]
      exact obsEntropy_le_log Q _ ((measurable_floorWord K).comp ((hu n).add measurable_const))
  · filter_upwards [joint_ae_shift_floor_regular Q ρ U hU] with ξ hξ
    apply obsEntropy_tendsto_of_ae_eventual Q
    · intro n
      exact (measurable_floorWord K).comp ((hu n).add measurable_const)
    · exact (measurable_floorWord K).comp (hU.add measurable_const)
    · filter_upwards [hξ,hlim] with x hx hX
      have hV := hX.add tendsto_const_nhds (b:=ξ)
      have hstable := hV.eventually (floor_grid_eventually_const hx)
      filter_upwards [hstable] with n hn
      funext i
      exact congrArg (clipCoordinate K) (congrFun hn i)

end MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
