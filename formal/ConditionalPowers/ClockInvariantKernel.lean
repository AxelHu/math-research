import ConditionalPowers.ClockActualInvariant
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Tactic

/-! The actual stopped kernel is measurable under its normalized Haar
law, and the explicit stationary identity on measurable sets is
therefore a stationarity identity of probability measures (bind). -/
noncomputable section
namespace ConditionalPowers.ClockInvariantKernel
open MeasureTheory Measure Set Finset
open OrdinaryStop ClockActualWordProbability ClockPositiveSupport ClockActualTransport
open ClockHaarMass ClockActualInvariant ClockDensityNormalization ClockStateLaw
open ClockReachable JointClockSemigroup ProductClockEquilibrium RealClockStationary
open scoped ENNReal Nat
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]

omit [∀ i,Nonempty (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem equilibriumLaw_ae_halfOpen
    (p : ∀ i,Measure (A i)) (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (R : I→ℝ) (hR : ∀ i a,d i a≤R i) :
    ∀ᵐ x : clockSubgroup d U ∂equilibriumLaw p d U,∀ i,subgroupDelay d U i x∈Ico 0 (R i) := by
  unfold equilibriumLaw normalizedLaw
  apply ae_smul_measure
  have hdm : Measurable (jointDensity (atomWeight p) d (subgroupDelay d U)) :=
    jointDensity_measurable _ _ _ (fun i=>((continuous_delay i).comp continuous_subtype_val).measurable)
  rw [ae_withDensity_iff hdm]
  exact ae_of_all _ (fun x hD i=>by
    by_contra h
    apply hD
    exact Finset.prod_eq_zero (Finset.mem_univ i) (survivalDensity_zero_outside _ _ (hR i) h))

omit [∀ i,Nonempty (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem equilibriumLaw_ae_nonneg
    (p : ∀ i,Measure (A i)) (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) :
    ∀ᵐ x : clockSubgroup d U ∂equilibriumLaw p d U,∀ i,0≤subgroupDelay d U i x := by
  unfold equilibriumLaw normalizedLaw
  apply ae_smul_measure
  have hdm : Measurable (jointDensity (atomWeight p) d (subgroupDelay d U)) :=
    jointDensity_measurable _ _ _ (fun i=>((continuous_delay i).comp continuous_subtype_val).measurable)
  rw [ae_withDensity_iff hdm]
  exact ae_of_all _ (fun x hD i=>by
    by_contra h
    apply hD
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [survivalDensity,if_neg h]))

theorem actualLaw_equilibrium_aemeasurable
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (pad : ∀ i,A i) (t : ℝ) {ε : ℝ} (hε : 0<ε) (hLower : ∀ i a,ε≤d i a) :
    AEMeasurable (fun x : clockSubgroup d U=>actualLaw p d hd U pad t (x:Joint G))
      (equilibriumLaw p d U) := by
  classical
  let Γ := clockSubgroup d U
  let r := subgroupDelay d U
  let n := ⌈t/ε⌉₊+1
  let C := ∀ i,ClockWords (A i) n
  let E (w : C) (x : Γ) := (x:Joint G)*element d U t (fun i=>(decode (w i)).reverse)
  let B (w : C) (x : Γ) := branchMass p d (r · x) t (fun i=>decode (w i))
  let F (x : Γ) : Measure (Joint G) := ∑ w : C,B w x • Measure.dirac (E w x)
  have hR (i : I) : Measurable (r i) := ((continuous_delay i).comp continuous_subtype_val).measurable
  have hE (w : C) : Measurable (E w) :=
    (continuous_subtype_val.mul continuous_const).measurable
  have hB (w : C) : Measurable (B w) := by
    refine Measurable.ite ?_ measurable_const measurable_const
    have hS : {x : Γ | ∀ i,sourceTest (d i) t (r i x) (decode (w i))}=
        ⋂ i,(r i) ⁻¹' {v : ℝ | sourceTest (d i) t v (decode (w i))} := by
      ext x
      simp only [mem_setOf_eq,mem_iInter,Set.mem_preimage]
    rw [hS]
    exact MeasurableSet.iInter (fun i=>(sourceTest_measurable (d i) t (decode (w i))).preimage (hR i))
  have hF : Measurable F := Measure.measurable_of_measurable_coe _ (fun V hV=>by
    change Measurable (fun x : Γ=>(∑ w : C,B w x • Measure.dirac (E w x)) V)
    simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hV]
    exact Finset.measurable_sum _ (fun w _=>(hB w).mul (measurable_const.indicator (hV.preimage (hE w)))))
  refine hF.aemeasurable.congr ?_
  filter_upwards [equilibriumLaw_ae_nonneg p d U] with x hx
  apply Measure.ext
  intro V hV
  have e := Nat.le_ceil (t/ε)
  have hN (i : I) (z : ℕ→A i) : t-delay (x:Joint G) i≤elapsed (d i) z n := by
    have tN : t≤(n:ℝ)*ε := (div_le_iff₀ hε).mp (e.trans (by dsimp only [n]; push_cast; linarith))
    exact (sub_le_self t (hx i)).trans (tN.trans (elapsed_lower _ z n ε (hLower i)))
  rw [actualLaw_bounded_word_sum p d hd U pad t _ _ hN V hV]
  change (∑ w : C,B w x • Measure.dirac (E w x)) V=_
  simp only [Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ hV]
  exact Finset.sum_congr rfl (fun w _=>by
    change B w x * V.indicator (fun _=>1) (E w x) = if E w x∈V then B w x else 0
    split_ifs with hw
    · rw [Set.indicator_of_mem hw,mul_one]
    · rw [Set.indicator_of_notMem hw,mul_zero])

theorem equilibrium_actual_bind
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    [MeasurableMul (clockSubgroup d U)]
    (pad : ∀ i,A i) {t ε : ℝ} (ht : 0≤t) (hε : 0<ε) (hLower : ∀ i a,ε≤d i a) :
    (equilibriumLaw p d U).bind (fun x=>actualLaw p d hd U pad t (x:Joint G))=
      (equilibriumLaw p d U).map (fun x : clockSubgroup d U=>(x:Joint G)) := by
  apply Measure.ext
  intro V hV
  rw [Measure.bind_apply hV (actualLaw_equilibrium_aemeasurable p d hd U pad t hε hLower)]
  exact equilibriumLaw_actual_stationary p d hd U pad ht hε hLower V hV

#print axioms equilibrium_actual_bind
end ConditionalPowers.ClockInvariantKernel
