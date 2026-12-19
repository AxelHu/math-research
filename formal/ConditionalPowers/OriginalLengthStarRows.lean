import ConditionalPowers.OriginalMixedStarEdges
import ConditionalPowers.OriginalStarReparamMotion
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function Filter Topology
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalLengthStarRows
open OriginalMixedStarArms OriginalMixedStarEdges
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
def weight (E:Edge Y) (p y:Y):ℝ:=match E with
  | .dot=>1
  | .length N ..=>1/(2*N (y-p))
theorem nonzero (E:Edge Y) (p y:Y) (sep:y≠p):weight E p y≠0:=by
  cases E with
  | dot=>exact one_ne_zero
  | length N C lip nn hom zero J an der=>
    have h:N (y-p)≠0:=fun hv=>sep (sub_eq_zero.mp ((zero _).mp hv))
    exact one_div_ne_zero (mul_ne_zero (by norm_num) h)
/-- Although the length may fail to be differentiable at collisions, away from collisions its raw row is precisely the nonzero scalar multiple of the original squared row. -/
theorem derivative (E:Edge Y) (G:X→Y) {x:X} (d:DifferentiableAt ℝ G x) (p:Y) (sep:G x≠p):
    HasFDerivAt (fun z=>val E p (G z)) ((weight E p (G x)) • ((cov (arm E) p (G x)).comp (fderiv ℝ G x))) x:=by
  cases E with
  | dot=>simpa [val,weight,arm,cov] using ((innerSL ℝ p).hasFDerivAt.comp x d.hasFDerivAt)
  | length N C lip nn hom zero J an der=>
    have nz:N (G x-p)≠0:=fun hv=>sep (sub_eq_zero.mp ((zero _).mp hv))
    have h:=((der (G x-p)).comp x (d.hasFDerivAt.sub_const p)).sqrt (by exact pow_ne_zero 2 nz)
    simpa [val,weight,arm,cov,Real.sqrt_sq (nn _),Function.comp_def] using h
/-- The original norm need not be postulated C2: this follows off zero from the manuscript's analytic differential of its square and positive length. -/
theorem smooth (E:Edge Y) (q:Y×Y) (sep:q.2≠q.1):ContDiffAt ℝ 2 (fun z:Y×Y=>weight E z.1 z.2) q:=by
  cases E with
  | dot=>exact contDiffAt_const
  | length N C lip nn hom zero J an der=>
    let v:=q.2-q.1
    have nz:v≠0:=sub_ne_zero.mpr sep
    have hn : N v≠0:=fun h=>nz ((zero _).mp h)
    have sq:ContDiffAt ℝ 2 (fun w=>(N w)^2) v:=by
      apply (contDiffAt_succ_iff_hasFDerivAt (n:=1)).mpr
      exact ⟨J,⟨univ,univ_mem,fun x _=>der x⟩,(an v nz).contDiffAt⟩
    have norm:ContDiffAt ℝ 2 N v:=by
      have hs:=sq.sqrt (by exact pow_ne_zero 2 hn)
      simpa [Real.sqrt_sq (nn _)] using hs
    have sub':ContDiffAt ℝ 2 (fun z:Y×Y=>z.2-z.1) q:=contDiffAt_snd.sub contDiffAt_fst
    have out:=norm.comp q sub'
    exact contDiffAt_const.div (contDiffAt_const.mul out) (mul_ne_zero (by norm_num) hn)
#print axioms derivative
#print axioms smooth
end ConditionalPowers.OriginalLengthStarRows
