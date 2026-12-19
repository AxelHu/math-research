import MultiplicativeConvolutions.ScalarDimensionAllLaws
import Mathlib.Probability.Independence.Basic

/-! The arithmetic-product theorem on any probability space, stated directly in terms of the Hausdorff dimensions of the marginal laws. The Hausdorff dimension used here is an infimum over full-probability Borel sets; it is not the dimension of the topological support. -/
noncomputable section
namespace MultiplicativeConvolutions.HausdorffLawProduct
open Set Filter MeasureTheory ProbabilityTheory Topology
open MultiplicativeConvolutions.ScalarDimensionAllLaws MultiplicativeConvolutions.BareAffineSystem
open MultiplicativeConvolutions.ProductObservation MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CanonicalRateParameters MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.FiniteGridObservationEntropy MultiplicativeConvolutions.ShiftAveragedEntropyContinuity
open MultiplicativeConvolutions.AveragedOriginalClockEntropy MultiplicativeConvolutions.OriginalClockBlockEntropy
open scoped ENNReal
def fullHausdorff (ν : Measure ℝ) : ℝ≥0∞ := ⨅ T : {T : Set ℝ // MeasurableSet T ∧ ν T=1},dimH T.val
theorem dimension_formula {m : ℕ} [NeZero m] (b s : Fin m→ℝ) (hs : ∀ j,0 < |s j| ∧ |s j|<1)
    (μ : Measure (Fin m)) [IsProbabilityMeasure μ] (hp : ∀ j,0<μ {j}) :
    let ν:=rawLaw (invariantCode b s hs) μ
    0≤lowerDimension ν ∧ fullHausdorff ν=ENNReal.ofReal (lowerDimension ν):=by
  let C:=invariantCode b s hs
  let ν:=rawLaw C μ
  letI : IsProbabilityMeasure ν:=inferInstanceAs (IsProbabilityMeasure (rawLaw C μ))
  obtain ⟨ht,_,hLo,S,hm,hFull,hDim⟩:=all_scalar_dimensions b s hs μ hp
  change 0≤lowerDimension ν ∧ fullHausdorff ν=ENNReal.ofReal (lowerDimension ν)
  constructor
  · apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t hpos
    rw [true_marginal_grid ν _ (original_bound C μ ⌈C.D+|C.center|⌉₊ (Nat.le_ceil _)) t]
    exact div_nonneg (obsEntropy_nonnegative ν _) hpos.le
  · apply le_antisymm
    · change (⨅ T : {T : Set ℝ // MeasurableSet T ∧ ν T=1},dimH T.val)≤_
      exact (iInf_le _ (⟨S,hm,(prob_compl_eq_zero_iff hm).mp hFull⟩ : {T : Set ℝ // MeasurableSet T ∧ ν T=1})).trans_eq hDim
    · apply le_iInf
      intro T
      exact hLo T.val (T.property.2.trans_ne one_ne_zero)
variable {I Ω : Type*} [Fintype I] [MeasurableSpace Ω] {m : I→ℕ} [∀ i,NeZero (m i)]
theorem independent_product (P : Measure Ω) [IsProbabilityMeasure P] (X : I→Ω→ℝ)
    (hm : ∀ i,AEMeasurable (X i) P) (hind : iIndepFun X P)
    (b s : ∀ i,Fin (m i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)] (hp : ∀ i j,0<μ i {j})
    (hLaw : ∀ i,P.map (X i)=laws b s hs μ i) (hz : ∀ i,(P.map (X i)) {0}≠1)
    (hDim : 1<∑ i,fullHausdorff (P.map (X i))) :
    P.map (fun ω=>∏ i,X i ω)≪volume:=by
  have hD (i : I) := dimension_formula (b i) (s i) (hs i) (μ i) (hp i)
  have h₀ (i) : 0≤lowerDimension (laws b s hs μ i):=(hD i).1
  have hH (i) : fullHausdorff (P.map (X i))=ENNReal.ofReal (lowerDimension (laws b s hs μ i)):=by
    rw [hLaw]; exact (hD i).2
  simp_rw [hH] at hDim
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>h₀ i),←ENNReal.ofReal_one] at hDim
  have hpos : 1<∑ i,lowerDimension (laws b s hs μ i):=lt_of_not_ge (fun h=>hDim.not_ge (ENNReal.ofReal_le_ofReal h))
  have hAC:=bare_product b s hs μ hp (fun i=>by rw [←hLaw];exact hz i) hpos
  have hJoint := (iIndepFun_iff_map_fun_eq_pi_map hm).mp hind
  simp_rw [hLaw] at hJoint
  rw [←hJoint, AEMeasurable.map_map_of_aemeasurable continuous_observation.measurable.aemeasurable
    (aemeasurable_pi_lambda _ hm)] at hAC
  exact hAC
end MultiplicativeConvolutions.HausdorffLawProduct
