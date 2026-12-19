import ConditionalPowers.ActualPastLaw
import ConditionalPowers.NormalizedWordOperator
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Real
namespace ConditionalPowers.TerminalParentTest
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry NormalizedWordOperator
variable {I:Type*} [Fintype I] {A T:I→Type*} [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Convert a test on an original *terminal translation*, not on a
random fresh sample, into the admissible ball for the child under its
true incoming frame. The terminal coding error is paid only once. -/
theorem physical (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (a m M:ℝ) (ha:0<a) (hm:0<m) (ht:a*m≤M)
    (N K:I→ℕ) (hN:∀ i x,log a≤elapsed (d i) x (N i)) (hK:∀ i x,log M≤elapsed (d i) x (K i))
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (Q:(∀ i,T i)→L[ℝ]Y) (y:Y) (D:ℝ) (z:Addr A) :
    let i:=read d (fun _=>log a) N hN pad z
    let u:=read d (fun _=>log M) K hK pad z
    let k:=fun j=>(i j).1.val
    let F:=op L a N pad i
    ‖Q (shift L b K pad u)-y‖≤D/(a*m) →
    ‖Q (F (eval code (ActualPastLaw.tail k z)))-a • (y-Q (shift L b N pad i))‖≤(D+‖Q‖*R)/m := by
  intro i u k F hit
  let v:=eval code (ActualPastLaw.tail k z)
  let c:=shift L b N pad i
  let b₀:=shift L b K pad u
  have hM:0<M:=(mul_pos ha hm).trans_le ht
  have spl : eval code z=c+a⁻¹ • (F v):=split L b code rec d _ N hN pad z a ha.ne'
  have e : Q (F v)-a • (y-Q c)=a • (Q (eval code z)-y) := by
    rw [spl,map_add,map_smul,smul_sub,smul_sub,smul_add,smul_smul,mul_inv_cancel₀ ha.ne',one_smul];abel
  have hb : ‖eval code z-b₀‖≤M⁻¹*R := distance L b code rec d hL M hM K hK pad R hr z
  have hsmall : M⁻¹*R≤(a*m)⁻¹*R := mul_le_mul_of_nonneg_right (inv_anti₀ (mul_pos ha hm) ht) hR
  have hdiff:‖Q (eval code z)-Q b₀‖≤‖Q‖*((a*m)⁻¹*R) := by
    rw [←map_sub];exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb.trans hsmall) (norm_nonneg _))
  change ‖Q (F v)-a • (y-Q c)‖≤_
  rw [e,norm_smul_of_nonneg ha.le]
  calc
    _ ≤ a*(‖Q (eval code z)-Q b₀‖+‖Q b₀-y‖) := mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using dist_triangle (Q (eval code z)) (Q b₀) y) ha.le
    _ ≤ a*(‖Q‖*((a*m)⁻¹*R)+D/(a*m)) := mul_le_mul_of_nonneg_left (add_le_add hdiff hit) ha.le
    _ = _ := by field_simp;ring
#print axioms physical
end ConditionalPowers.TerminalParentTest
