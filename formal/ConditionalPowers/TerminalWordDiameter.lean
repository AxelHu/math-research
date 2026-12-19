import ConditionalPowers.RealStopGeometry
import ConditionalPowers.NormalizedWordOperator
import Mathlib.Tactic
noncomputable section
open Set Real
namespace ConditionalPowers.TerminalWordDiameter
open RealStopGeometry TransferStops OrdinaryStop StoppedAffineProduct
variable {I:Type*} [Fintype I] {A T:I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- The actual terminal translations through a common (possibly much
earlier) stopped word lie within twice the coded support radius times
the earlier scale. No property is demanded on infeasible pairs. -/
theorem radius (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (Q:(∀ i,T i)→L[ℝ] F) (a M:ℝ) (hm:exp a≤M)
    (N Nt:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i)) (ht:∀ i x,log M≤elapsed (d i) x (Nt i))
    (z:Addr A) :
    let W:=read d (fun _=>a) N hN pad
    let Tm:=read d (fun _=>log M) Nt ht pad
    ‖Q (shift L b Nt pad (Tm z))-Q (shift L b N pad (W z))‖≤2*‖Q‖*R*exp (-a) := by
  intro W Tm
  have hM:0<M:=(exp_pos _).trans_le hm
  have h₀:=RealStopGeometry.distance L b code rec d hL M hM Nt ht pad R hr z
  have hN':∀ i x,log (exp a)≤elapsed (d i) x (N i):=by simpa only [log_exp] using hN
  have h₁:=RealStopGeometry.distance L b code rec d hL (exp a) (exp_pos _) N hN' pad R hr z
  have same (t:ℝ) (eq:t=a) (hh:∀ i x,t≤elapsed (d i) x (N i)):read d (fun _=>t) N hh pad z=W z:=by subst t;rfl
  change ‖eval code z-shift L b N pad (read d (fun _=>log (exp a)) N hN' pad z)‖≤(exp a)⁻¹*R at h₁
  rw [same _ (log_exp a) hN',←exp_neg] at h₁
  have hsmall: M⁻¹*R≤exp (-a)*R:=mul_le_mul_of_nonneg_right (by rw [exp_neg];exact inv_anti₀ (exp_pos _) hm) hR
  rw [←map_sub]
  apply (Q.le_opNorm _).trans
  have H:‖shift L b Nt pad (Tm z)-shift L b N pad (W z)‖≤2*(exp (-a)*R) := by
    have h:=dist_triangle (shift L b Nt pad (Tm z)) (eval code z) (shift L b N pad (W z))
    simp only [dist_eq_norm] at h
    rw [norm_sub_rev (shift L b Nt pad (Tm z)) (eval code z)] at h
    exact h.trans ((add_le_add (h₀.trans hsmall) h₁).trans_eq (by ring))
  exact (mul_le_mul_of_nonneg_left H (norm_nonneg _)).trans_eq (by ring)
#print axioms radius
end ConditionalPowers.TerminalWordDiameter
