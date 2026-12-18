import MultiplicativeConvolutions.CodedSublevelPowerLaw
import MultiplicativeConvolutions.ActualCylinderLoss

/-! A complete coded-measure sublevel estimate for a globally analytic
scalar function that is not identically zero. This instantiates the
analytic, affine, symbolic and stopped-iteration ingredients for the
actual independent product law. -/
noncomputable section
namespace MultiplicativeConvolutions.GlobalAnalyticSublevel
open Set Metric Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.UniformAnalyticJet
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualStoppedProductIdentity
open MultiplicativeConvolutions.ActualCylinderLoss
open MultiplicativeConvolutions.CodedSublevelPowerLaw
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.BernoulliPrefixLaw
open scoped ENNReal

variable {I : Type*} [Fintype I] [DecidableEq I] {m : ℕ} [NeZero m]

def rawLaw {E : Set ℝ} (S : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    Measure ℝ := (law μ).map S.code

instance {E : Set ℝ} (S : CodingData E m) (μ : Measure (Fin m)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (rawLaw S μ) :=
  Measure.isProbabilityMeasure_map S.code_measurable.aemeasurable

omit [DecidableEq I] [NeZero m] in
theorem rawCode_map (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.pi (fun i=>law (μ i))).map (rawCode E S)=Measure.pi (fun i=>rawLaw (S i) (μ i)) := by
  letI (i : I) : IsProbabilityMeasure ((law (μ i)).map (S i).code) := inferInstanceAs
    (IsProbabilityMeasure (rawLaw (S i) (μ i)))
  exact Measure.pi_map_pi (fun i=>(S i).code_measurable.aemeasurable)

theorem global_analytic_sublevel
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    (f : (I→ℝ)→ℝ) (hf : AnalyticOnNhd ℝ f Set.univ) (hnf : ∃ x,f x≠0) :
    ∃ α C c : ℝ,0<α ∧ 0<C ∧ 0<c ∧
      ∀ u,0<u → u<c → (Measure.pi (fun i=>rawLaw (S i) (μ i))).real {x | |f x|≤u}≤C*u^α := by
  classical
  let K := Set.univ.pi E
  have hK : IsCompact K := isCompact_univ_pi (fun i=>(S i).compact)
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hCont (n : ℕ) : Continuous (iteratedFDeriv ℝ n f) :=
    continuousOn_univ.mp ((hf.iteratedFDeriv n).continuousOn)
  obtain ⟨M0,δ,_,HJ⟩ := compact_uniform_nonzero_order (fun n (x : K)=>‖iteratedFDeriv ℝ n f x‖)
    (fun n=>((hCont n).comp continuous_subtype_val).norm)
    (fun x=>some_nonzero_jet isPreconnected_univ hf (Set.mem_univ (x : I→ℝ))
      (by simpa only [Set.mem_univ,true_and] using hnf))
  let M := M0+1
  have hM : 0<M := Nat.succ_pos _
  have hJet (z : K) : ∃ n≤M,iteratedFDeriv ℝ n f z≠0 := by
    obtain ⟨n,hn,H⟩ := HJ z
    exact ⟨n,hn.trans (Nat.le_succ _),norm_pos_iff.mp (lt_of_lt_of_le ‹0<δ› H)⟩
  have hD0 (i : I) : 0≤(S i).D := by
    simpa only [dist_self] using ((S i).diameter_bound _ (S i).center_mem _ (S i).center_mem)
  let R := ∑ i,(S i).D
  have hR : 0≤R := Finset.sum_nonneg (fun i _=>hD0 i)
  have hCarry (y : I→ℕ→Fin m) : ‖jointCode E S y‖≤R := by
    apply (pi_norm_le_iff_of_nonneg hR).mpr
    intro i
    have H := (S i).diameter_bound _ ((S i).code_mem (y i)) _ (S i).center_mem
    exact (by simpa only [jointCode,centeredCode,Real.norm_eq_abs,←Real.dist_eq] using H : ‖jointCode E S y i‖≤(S i).D).trans
      (Finset.single_le_sum (fun i _=>hD0 i) (Finset.mem_univ i))
  let LSet := (fun y : (I→ℝ)×(I→ℝ)=>y.1+y.2) '' (K ×ˢ closedBall (0:I→ℝ) R)
  have hLSet : IsCompact LSet := (hK.prod (isCompact_closedBall _ _)).image
    (continuous_fst.add continuous_snd)
  obtain ⟨L0,hL0⟩ := hLSet.bddAbove_image (hCont (M+1)).norm.continuousOn
  let L := max L0 0
  have hL : 0≤L := le_max_right _ _
  have hNext (z : K) (w : I→ℝ) (hw : ‖w‖≤1*R) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
      ‖iteratedFDeriv ℝ (M+1) f ((z:I→ℝ)+t • w)‖≤L := by
    apply le_trans ?_ (le_max_left L0 0)
    apply hL0
    refine ⟨(z:I→ℝ)+t • w,⟨((z:I→ℝ),t • w),⟨z.2,?_⟩,rfl⟩,rfl⟩
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by simpa only [one_mul] using hw)
  have hβ : 0<Real.exp (-B) := Real.exp_pos _
  have hβ1 : Real.exp (-B)≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB0.le)
  obtain ⟨n,ε,k,hε,hk,p,hp,HU⟩ := uniform_analytic_cylinder_loss E S μ hμ
    (fun _ : K=>f) (fun z : K=>z.1) M (fun _=>hf.analyticOn)
    (fun n _=>(hCont n).comp continuous_subtype_val) hJet hβ hβ1 zero_le_one hR hL hCarry hNext
  obtain ⟨α,C,c,hα,hC,hc,H⟩ := coded_power_bound_from_uniform_witness E S μ b s h hs
    ha hA hB0 hB hM f n hε hk hp (fun q hq hqε z hz v hv=>HU q hq hqε ⟨z,hz⟩ v hv)
  refine ⟨α,C,c,hα,hC,hc,fun u hu huc=>?_⟩
  have hF : MeasurableSet {x | |f x|≤u} := (isClosed_le (continuousOn_univ.mp hf.continuousOn).abs continuous_const).measurableSet
  have hMeas : Measurable (rawCode E S) :=
    measurable_pi_lambda _ (fun i=>(S i).code_measurable.comp (measurable_pi_apply i))
  rw [←rawCode_map E S μ,measureReal_def,Measure.map_apply hMeas hF]
  exact H u hu huc

end MultiplicativeConvolutions.GlobalAnalyticSublevel
