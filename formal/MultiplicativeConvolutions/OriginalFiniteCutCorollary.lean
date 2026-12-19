import MultiplicativeConvolutions.ReverseFiniteCuts
import MultiplicativeConvolutions.OriginalMonomialPositive
import MultiplicativeConvolutions.ExponentialSingularity

/-! Both strict alternatives for genuine input laws and joint positive-input real-power monomials. No conclusion is asserted at equality. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalFiniteCutCorollary
open Set MeasureTheory Matrix
open MultiplicativeConvolutions.ReverseFiniteCuts MultiplicativeConvolutions.OriginalFiniteCuts
open MultiplicativeConvolutions.OriginalMonomialPositive MultiplicativeConvolutions.ExponentialSingularity
open MultiplicativeConvolutions.FiniteCutCriterion MultiplicativeConvolutions.SeparableDifferential
open MultiplicativeConvolutions.CutFromPerturbations MultiplicativeConvolutions.WeightedCriterion
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.NonAffineSlopeVariation MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.ExponentialTransport
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n : I→ℕ} [∀ i,NeZero (n i)] {q : ℕ} [NeZero q]
variable (b s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
include hp hn
theorem both_cuts (A : Matrix (Fin q) I ℝ) {Ω : I→Set ℝ} (ho : ∀ i,IsOpen (Ω i)) (hc : ∀ i,IsPreconnected (Ω i))
    (hne : ∀ i,(Ω i).Nonempty) {φ : I→ℝ→ℝ} (hf : ∀ i,AnalyticOnNhd ℝ (φ i) (Ω i)) (hna : ∀ i,NonAffine (Ω i) (φ i)) :
    let w (i : I):=lowerDimension (laws b s hs μ i)
    let M:=((Measure.pi (laws b s hs μ)).restrict (box Ω)).map (fun x=>eucl (separated A φ x))
    (Cuts A w→M≪volume) ∧ ((∃ S : Finset I,(cutRank (column A) S:ℝ)+weight w Sᶜ<q)→M ⟂ₘ volume):=by
  refine ⟨positive_finite_cuts b s hs μ hp hn ho hc hne A hf hna,?_⟩
  rintro ⟨S,hS⟩
  exact reverse_finite_cut b s hs μ hp hn A S ho hf hS
theorem monomial_both_cuts (A : Matrix (Fin q) I ℝ) :
    let w (i : I):=lowerDimension (laws b s hs μ i)
    let M:=((Measure.pi (laws b s hs μ)).restrict (box (fun _=>Ioi 0))).map (fun x=>eucl (monomial A x))
    (Cuts A w→M≪volume) ∧ ((∃ S : Finset I,(cutRank (column A) S:ℝ)+weight w Sᶜ<q)→M ⟂ₘ volume):=by
  refine ⟨positive_monomial_cuts b s hs μ hp hn A,?_⟩
  rintro ⟨S,hS⟩
  let Ω : I→Set ℝ:=fun _=>Ioi 0
  let P:=(Measure.pi (laws b s hs μ)).restrict (box Ω)
  let g (x : I→ℝ):=eucl (separated A (fun _=>Real.log) x)
  have hsing : P.map g ⟂ₘ volume:=reverse_finite_cut b s hs μ hp hn A S (Ω:=Ω) (fun _=>isOpen_Ioi) (fun _=>analyticOnNhd_log) hS
  have hg : Measurable g:=by
    apply (WithLp.measurable_toLp 2 (Fin q→ℝ)).comp
    exact measurable_pi_lambda _ (fun j=>Finset.measurable_fun_sum _ (fun i _=>measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply i))))
  have he:=map_exp_singular hsing
  rw [Measure.map_map coordExp_continuous.measurable hg] at he
  have hEq : (coordApply Real.exp ∘ g) =ᵐ[P] (fun x=>eucl (monomial A x)):=by
    filter_upwards [ae_restrict_mem (μ:=Measure.pi (laws b s hs μ)) (open_box (Ω:=Ω) (fun _=>isOpen_Ioi)).measurableSet] with x hx
    exact monomial_on_positive A (mem_box.mp hx)
  rwa [Measure.map_congr hEq] at he
end MultiplicativeConvolutions.OriginalFiniteCutCorollary
