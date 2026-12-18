import ConditionalPowers.ClockActualTransport
import ConditionalPowers.ClockCanonicalHaar
import Mathlib.Tactic

/-! The actual infinite-address clock process preserves the normalized
Haar survival law. In particular, the reversed renewal calculation
has now been identified with the real shortest-stop transitions. -/
noncomputable section
namespace ConditionalPowers.ClockActualInvariant
open MeasureTheory Measure Set Finset
open OrdinaryStop ClockFreshTail ClockPositiveSupport ClockActualWordProbability
open ProductClockEquilibrium ClockReachable JointClockSemigroup ClockHaarMass
open ClockHaarStationary ClockCanonicalHaar ClockDensityNormalization RealClockStationary ReverseClockWords
open ClockActualTransport ClockStateLaw
open scoped ENNReal Nat
attribute [local instance] Classical.propDecidable

variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
variable [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
variable [∀ i,Group (G i)] [∀ i,TopologicalSpace (G i)] [∀ i,IsTopologicalGroup (G i)]
variable [∀ i,CompactSpace (G i)]
variable [MeasurableSpace (Joint G)] [BorelSpace (Joint G)]
variable [MeasurableSingletonClass (Joint G)]

def atomWeight (p : ∀ i,Measure (A i)) (i : I) (a : A i) : ℝ :=
  (p i {a}).toReal

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem prior_atoms (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (i : I) (w : List (A i)) :
    ENNReal.ofReal (prior (atomWeight p i) w)=(w.map (fun a=>p i {a})).prod := by
  induction w with
  | nil => exact ENNReal.ofReal_one
  | cons a w ih =>
    change ENNReal.ofReal (atomWeight p i a * prior (atomWeight p i) w)=
      p i {a} * (w.map (fun a=>p i {a})).prod
    rw [ENNReal.ofReal_mul (show 0≤atomWeight p i a from ENNReal.toReal_nonneg),ih]
    exact congrArg (fun v=>v*(w.map (fun a=>p i {a})).prod) (ENNReal.ofReal_toReal (measure_ne_top _ _))

omit [DecidableEq I] [∀ i,Nonempty (A i)] [∀ i,MeasurableSingletonClass (A i)] in
theorem branch_weight_density (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (r : I→ℝ) (t : ℝ) (w : ∀ i,List (A i)) :
    (∏ i,survivalDensity (atomWeight p i) (d i) (r i))*branchMass p d r t w =
      ∏ i,prefixDensity (atomWeight p i) (d i) t (w i) (r i) := by
  classical
  unfold branchMass
  split
  · rename_i h
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _=>by rw [prefixDensity,if_pos (h i),prior_atoms,mul_comm])
  · rename_i h
    obtain ⟨i,hi⟩ := not_forall.mp h
    rw [mul_zero,Finset.prod_eq_zero (Finset.mem_univ i) (by rw [prefixDensity,if_neg hi])]

omit [∀ i,CompactSpace (G i)] [MeasurableSingletonClass (Joint G)] in
theorem actualLaw_haar_stationary_lintegral
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    (pad : ∀ i,A i) (m : Measure (clockSubgroup d U)) [m.IsMulRightInvariant]
    [MeasurableMul (clockSubgroup d U)]
    (hs : ∀ i,∑ a,atomWeight p i a=1)
    {t ε : ℝ} (ht : 0≤t) (hε : 0<ε) (hLower : ∀ i a,ε≤d i a)
    (n : I→ℕ) (hn : ∀ i,t<(n i+1:ℝ)*ε)
    (V : Set (Joint G)) (hV : MeasurableSet V) :
    let m' := m.withDensity (jointDensity (atomWeight p) d (subgroupDelay d U))
    ∫⁻ x,actualLaw p d hd U pad t (x:Joint G) V ∂m' =
      (m'.map (fun x : clockSubgroup d U=>(x:Joint G))) V := by
  classical
  intro m'
  let Γ := clockSubgroup d U
  let r := subgroupDelay d U
  let D := jointDensity (atomWeight p) d r
  let C := ∀ i,ClockWords (A i) (n i+1)
  let T (w : C) := MeasurableEquiv.mulRight (liftWord d U t (fun i=>(decode (w i)).reverse))
  let ρ (w : C) (x : Γ) := ∏ i,prefixDensity (atomWeight p i) (d i) t (decode (w i)) (r i x)
  let W : Set Γ := (fun x : Γ=>(x:Joint G)) ⁻¹' V
  have hW : MeasurableSet W := hV.preimage measurable_subtype_coe
  have hr (i : I) : Measurable (r i) := ((continuous_delay i).comp continuous_subtype_val).measurable
  have hD : Measurable D := jointDensity_measurable _ _ _ hr
  have hD1 (x : Γ) : D x≤1 := jointDensity_le_one _ _ _
    (fun _ _=>ENNReal.toReal_nonneg) hs x
  have hρ (w : C) : Measurable (ρ w) :=
    Finset.measurable_prod _ (fun i _=>
      (prefixDensity_measurable (atomWeight p i) (d i) t (decode (w i))).comp (hr i))
  have hMeas (w : C) : Measurable ((T w ⁻¹' W).indicator (ρ w)) :=
    (hρ w).indicator (hW.preimage (T w).measurable)
  have hTerm (x : Γ) (w : C) :
      (T w ⁻¹' W).indicator (ρ w) x =
       D x*(if (x:Joint G)*element d U t (fun i=>(decode (w i)).reverse)∈V then
          branchMass p d (r · x) t (fun i=>decode (w i)) else 0) := by
    have e : D x*branchMass p d (r · x) t (fun i=>decode (w i))=ρ w x :=
      branch_weight_density p d (r · x) t (fun i=>decode (w i))
    by_cases hx : (x:Joint G)*element d U t (fun i=>(decode (w i)).reverse)∈V
    · rw [if_pos hx,Set.indicator_of_mem (show x∈T w ⁻¹' W from hx),e]
    · rw [if_neg hx,Set.indicator_of_notMem (show x∉T w ⁻¹' W from hx),mul_zero]
  have hPoint (x : Γ) : D x*(actualLaw p d hd U pad t (x:Joint G) V)=
      ∑ w : C,(T w ⁻¹' W).indicator (ρ w) x := by
    simp_rw [hTerm,← Finset.mul_sum]
    by_cases h : D x=0
    · rw [h,zero_mul,zero_mul]
    have h0 (i : I) : 0≤r i x := by
      by_contra! hneg
      apply h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [survivalDensity,if_neg (not_le.mpr hneg)])
    have hN (i : I) (z : ℕ→A i) : t-delay (x:Joint G) i≤elapsed (d i) z (n i+1) := by
      have b := elapsed_lower (d i) z (n i+1) ε (hLower i)
      push_cast at b
      exact (sub_le_self t (h0 i)).trans ((hn i).le.trans b)
    rw [actualLaw_bounded_word_sum p d hd U pad t _ _ hN V hV]
    rfl
  have hRaw := right_invariant_clock_stationary m r hr (subgroupDelay_mul d U) (atomWeight p)
    d (fun _ _=>ENNReal.toReal_nonneg) hs (fun _=>ε) (fun _=>hε.le) hLower n (fun _=>t)
    (fun _=>ht) hn (fun w=>liftWord d U t (fun i=>(decode (w i)).reverse))
    (fun w i=>liftReverseWord_delay d U t _ i)
  change ∑ w : C,Measure.map (T w) (m.withDensity (ρ w))=m' at hRaw
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable m hD
    (ae_of_all _ (fun x=>(hD1 x).trans_lt ENNReal.one_lt_top)),Measure.map_apply measurable_subtype_coe hV]
  simp only [Pi.mul_apply]
  simp_rw [hPoint]
  rw [lintegral_finset_sum _ (fun w _=>hMeas w)]
  have hR (w : C) : (∫⁻ x,(T w ⁻¹' W).indicator (ρ w) x ∂m)=
    (Measure.map (T w) (m.withDensity (ρ w))) W := by
    rw [Measure.map_apply (T w).measurable hW,withDensity_apply _ (hW.preimage (T w).measurable),
      lintegral_indicator (hW.preimage (T w).measurable)]
  simp_rw [hR]
  rw [← Measure.finset_sum_apply _ _ W,hRaw]

omit [Fintype I] [DecidableEq I] [∀ i,Nonempty (A i)] in
theorem atomWeight_sum_one (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (i : I) :
    ∑ a,atomWeight p i a=1 := by
  change ∑ a,(p i).real {a}=1
  rw [sum_measureReal_singleton,Finset.coe_univ,probReal_univ]

def equilibriumLaw (p : ∀ i,Measure (A i))
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) : Measure (clockSubgroup d U) :=
  normalizedLaw ((rightClockHaar d U).withDensity (jointDensity (atomWeight p) d (subgroupDelay d U)))

omit [∀ i,Nonempty (A i)] [MeasurableSingletonClass (Joint G)] in
theorem equilibriumLaw_probability
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (R : I→ℝ) (hUpper : ∀ i j,d i j≤R i) {ε : ℝ} (hε : 0<ε)
    (hLower : ∀ i j,ε≤d i j) :
    IsProbabilityMeasure (equilibriumLaw p d U) :=
  normalized_clockHaar_probability d U (atomWeight p) (fun _ _=>ENNReal.toReal_nonneg)
    (atomWeight_sum_one p) R hUpper hε hLower

omit [MeasurableSingletonClass (Joint G)] in
theorem equilibriumLaw_actual_stationary
    (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (d : ∀ i,A i→ℝ) (hd : ∀ i a,0<d i a) (U : ∀ i,A i→G i)
    [MeasurableMul (clockSubgroup d U)]
    (pad : ∀ i,A i) {t ε : ℝ} (ht : 0≤t) (hε : 0<ε) (hLower : ∀ i a,ε≤d i a)
    (V : Set (Joint G)) (hV : MeasurableSet V) :
    (∫⁻ x,actualLaw p d hd U pad t (x:Joint G) V ∂equilibriumLaw p d U)=
      ((equilibriumLaw p d U).map (fun x : clockSubgroup d U=>(x:Joint G))) V := by
  let n : I→ℕ := fun _=>⌈t/ε⌉₊
  have e := Nat.le_ceil (t/ε)
  have b (i : I) : t<(n i+1:ℝ)*ε := by
    exact (div_lt_iff₀ hε).mp (e.trans_lt (by dsimp only [n]; linarith))
  unfold equilibriumLaw normalizedLaw
  rw [lintegral_smul_measure,Measure.map_smul,Measure.smul_apply,
    actualLaw_haar_stationary_lintegral p d hd U pad (rightClockHaar d U)
      (atomWeight_sum_one p) ht hε hLower n b V hV]

#print axioms equilibriumLaw_probability
#print axioms equilibriumLaw_actual_stationary

#print axioms actualLaw_haar_stationary_lintegral
end ConditionalPowers.ClockActualInvariant
