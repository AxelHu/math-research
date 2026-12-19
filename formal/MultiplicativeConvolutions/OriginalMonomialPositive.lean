import MultiplicativeConvolutions.OriginalFiniteCuts
import MultiplicativeConvolutions.ExponentialTransport
/-! Strict finite cuts imply absolute continuity of the actual joint arithmetic monomials on positive inputs, with arbitrary real powers. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalMonomialPositive
open Set MeasureTheory Matrix
open MultiplicativeConvolutions.FiniteCutCriterion MultiplicativeConvolutions.SeparableDifferential
open MultiplicativeConvolutions.OriginalFiniteCuts MultiplicativeConvolutions.ExponentialTransport
open MultiplicativeConvolutions.BareAffineSystem MultiplicativeConvolutions.IntegerGridMarginal
open MultiplicativeConvolutions.CoordinateBallEnergy
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] {n : I→ℕ} [∀ i,NeZero (n i)] {q : ℕ} [NeZero q]
def monomial (A : Matrix (Fin q) I ℝ) (x : I→ℝ) (j : Fin q):=∏ i,(x i)^(A j i)
omit [DecidableEq I] [Nonempty I] [NeZero q] in
theorem monomial_on_positive (A : Matrix (Fin q) I ℝ) {x : I→ℝ} (hx : ∀ i,0<x i) :
    coordApply Real.exp (eucl (separated A (fun _=>Real.log) x))=eucl (monomial A x):=by
  apply WithLp.ofLp_injective
  funext j
  change Real.exp (∑ i,A j i*Real.log (x i))=∏ i,(x i)^(A j i)
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun i _=>by rw [Real.rpow_def_of_pos (hx i),mul_comm])
theorem positive_monomial_cuts
    (b s : ∀ i,Fin (n i)→ℝ) (hs : ∀ i j,0 < |s i j| ∧ |s i j|<1)
    (μ : ∀ i,Measure (Fin (n i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(laws b s hs μ i).support.Nontrivial)
    (A : Matrix (Fin q) I ℝ) (hcuts : Cuts A (fun i=>lowerDimension (laws b s hs μ i))) :
    ((Measure.pi (laws b s hs μ)).restrict (box (fun _=>Ioi 0))).map (fun x=>eucl (monomial A x))≪volume:=by
  let Ω : I→Set ℝ:=fun _=>Ioi 0
  let P:=(Measure.pi (laws b s hs μ)).restrict (box Ω)
  let g (x : I→ℝ):=eucl (separated A (fun _=>Real.log) x)
  have hac : P.map g≪volume:=positive_finite_cuts b s hs μ hp hn (Ω:=Ω) (fun _=>isOpen_Ioi)
    (fun _=>isPreconnected_Ioi) (fun _=>nonempty_Ioi) A (fun _=>analyticOnNhd_log) (fun _=>log_nonAffine) hcuts
  have hg : Measurable g:=by
    apply (WithLp.measurable_toLp 2 (Fin q→ℝ)).comp
    exact measurable_pi_lambda _ (fun j=>Finset.measurable_fun_sum _ (fun i _=>measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply i))))
  have he:=map_exp_ac hac
  rw [Measure.map_map coordExp_continuous.measurable hg] at he
  have heq : (coordApply Real.exp ∘ g) =ᵐ[P] (fun x=>eucl (monomial A x)):=by
    filter_upwards [ae_restrict_mem (μ:=Measure.pi (laws b s hs μ)) (open_box (Ω:=Ω) (fun _=>isOpen_Ioi)).measurableSet] with x hx
    exact monomial_on_positive A (mem_box.mp hx)
  rwa [Measure.map_congr heq] at he
end MultiplicativeConvolutions.OriginalMonomialPositive
