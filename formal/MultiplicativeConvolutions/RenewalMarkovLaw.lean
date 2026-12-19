import MultiplicativeConvolutions.DependentShiftedCuts

/-! Exact fresh tails after the actual simultaneous clock stop and
the resulting Markov semigroup on signed states. -/
noncomputable section
namespace MultiplicativeConvolutions.RenewalMarkovLaw
open Set Finset MeasureTheory
open MultiplicativeConvolutions.FirstClockCut
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.StoppedCylinders
open MultiplicativeConvolutions.ActualRenewalState
open MultiplicativeConvolutions.DependentShiftedCuts
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped ENNReal

variable {I : Type*} [Fintype I] {n : I→ℕ} [∀ i,NeZero (n i)]
  (s : ∀ i,Fin (n i)→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
  (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]

theorem actual_joint_state_and_tail (t : ℝ) (c : State I)
    (f : State I×Path n→ℝ≥0∞) (hf : Measurable f) :
    let P := Measure.pi (fun i=>law (μ i))
    (∫⁻ x,f (advance s ha hA t c x,unused s ha hA t c x) ∂P) =
      ∫⁻ x,∫⁻ y,f (advance s ha hA t c x,y) ∂P ∂P := by
  classical
  let P := Measure.pi (fun i=>law (μ i))
  change (∫⁻ x,f (advance s ha hA t c x,unused s ha hA t c x) ∂P) =
    ∫⁻ x,∫⁻ y,f (advance s ha hA t c x,y) ∂P ∂P
  have hK (i : I) : ∃ k : ℕ,t-(c i).1≤(k:ℝ)*a := by
    obtain ⟨k,hk⟩ := exists_nat_gt ((t-(c i).1)/a)
    exact ⟨k,((div_lt_iff₀ ha).mp hk).le⟩
  choose K hK using hK
  let B := shiftedGoodKeys s ha hA t c K
  obtain ⟨hB,hDis⟩ := shifted_cut_partition s ha hA t c K hK
  have split (F : Path n→ℝ≥0∞) :
      (∫⁻ x,F x ∂P)=∑ w∈B,∫⁻ x in stopCell w,F x ∂P := by
    calc
      _ = ∫⁻ x in (⋃ w∈shiftedGoodKeys s ha hA t c K, stopCell w),F x ∂P := by
        rw [hB,Measure.restrict_univ]
      _ = _ := lintegral_biUnion_finset hDis (fun _ _=>measurable_stopCell _) F
  rw [split,split]
  apply Finset.sum_congr rfl
  intro w hw
  let A := stopCell w
  let d := advance s ha hA t c (fun i=>extend (w i))
  have hAset : MeasurableSet A := measurable_stopCell w
  have hState (x : Path n) (hx : x∈A) :
      advance s ha hA t c x=d ∧ unused s ha hA t c x=armTails w x :=
    same_state_on_key s ha hA t c hw hx
  have hae := ae_restrict_mem (μ:=P) hAset
  calc
    _ = ∫⁻ x in A,f (d,armTails w x) ∂P := by
      apply lintegral_congr_ae
      filter_upwards [hae] with x hx
      rw [(hState x hx).1,(hState x hx).2]
    _ = ∫⁻ y,f (d,y) ∂((P.restrict A).map (armTails w)) := by
      have Hf : Measurable (fun y : Path n=>f (d,y)) :=
        hf.comp (measurable_const.prodMk measurable_id)
      exact (lintegral_map Hf (measurable_armTails w)).symm
    _ = P A*(∫⁻ y,f (d,y) ∂P) := by
      rw [armTails_restrict_map μ w,lintegral_smul_measure,smul_eq_mul]
    _ = ∫⁻ x in A,(∫⁻ y,f (d,y) ∂P) ∂P := by
      rw [lintegral_const,Measure.restrict_apply_univ,mul_comm]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hae] with x hx
      rw [(hState x hx).1]

theorem actual_markov_semigroup (t : ℝ) {b : ℝ} (hb : 0≤b) (c : State I)
    (f : State I→ℝ≥0∞) (hf : Measurable f) :
    let P := Measure.pi (fun i=>law (μ i))
    (∫⁻ x,f (advance s ha hA (t+b) c x) ∂P) =
      ∫⁻ x,∫⁻ y,f (advance s ha hA b (advance s ha hA t c x) y) ∂P ∂P := by
  simp only [advance_semigroup_pointwise s ha hA t hb c]
  exact actual_joint_state_and_tail s ha hA μ t c (fun p=>f (advance s ha hA b p.1 p.2))
    (hf.comp (measurable_advance s ha hA b))

end MultiplicativeConvolutions.RenewalMarkovLaw
