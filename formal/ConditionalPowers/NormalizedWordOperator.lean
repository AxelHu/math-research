import ConditionalPowers.RealStopGeometry
import Mathlib.Tactic
noncomputable section
open Real Set MeasureTheory
namespace ConditionalPowers.NormalizedWordOperator
open OrdinaryStop TransferStops ClockComposition ClockFrames StoppedAffineProduct StoppedFrameBounds
variable {I : Type*} [Fintype I] {A T : I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]

def op (L : ∀ i,A i→T i→L[ℝ] T i) (M:ℝ) (N:I→ℕ) (pad:∀ i,A i) (w:Words A N) :
    (∀ i,T i)→L[ℝ](∀ i,T i) := ContinuousLinearMap.pi fun i=>
  (M • wordLinear (L i) (w i).1.val (complete N pad w i)).comp (ContinuousLinearMap.proj i)

omit [Fintype I] in
theorem op_apply (L : ∀ i,A i→T i→L[ℝ] T i) (M:ℝ) (N:I→ℕ) (pad:∀ i,A i) (w:Words A N)
    (x:∀ i,T i) : op L M N pad w x=frame L M N pad w x := rfl

def frames (L : ∀ i,A i→T i→L[ℝ] T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i) :
    Set ((∀ i,T i)→L[ℝ](∀ i,T i)) :=
  {C | ∃ (M:ℝ) (_:1≤M) (N:I→ℕ) (hN:∀ i x,log M≤elapsed (d i) x (N i)) (z:Addr A),
    C=op L M N pad (read d (fun _=>log M) N hN pad z)}

theorem bounded (L : ∀ i,A i→T i→L[ℝ] T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) :
    frames L d pad ⊆ Metric.closedBall 0 1 := by
  rintro C ⟨M,hM,N,hN,z,rfl⟩
  simp only [Metric.mem_closedBall,dist_zero_right]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x=>by
    rw [one_mul,op_apply]
    exact contracting L d hL M (zero_lt_one.trans_le hM) N hN pad z x

theorem compact [∀ i,FiniteDimensional ℝ (T i)] (L : ∀ i,A i→T i→L[ℝ] T i)
    (d:∀ i,A i→ℝ) (pad:∀ i,A i) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) :
    IsCompact (closure (frames L d pad)) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
    (closure_minimal (bounded L d pad hL) Metric.isClosed_closedBall)

omit [Fintype I] in
theorem residual (d:∀ i,A i→ℝ) {a B:ℝ} (ha:0≤a) (hB:0≤B) (hmax:∀ i c,d i c≤B)
    (N:I→ℕ) (hN:∀ i x,a≤elapsed (d i) x (N i)) (z:Addr A) (i:I) :
    let k:=cutIndex (d i) a (N i) (hN i) (z i)
    0≤elapsed (d i) (z i) k-a ∧ elapsed (d i) (z i) k-a≤B := by
  intro k
  let q:=fun (x:ℕ→A i)=>cutIndex (d i) a (N i) (hN i) x
  have hk : k=q (z i) := rfl
  have H:=residual_bounds (d i) (z i) 0 a (N i) (by simpa only [sub_zero] using hN i)
  simp only [sub_zero,zero_add] at H
  change 0≤elapsed (d i) (z i) k-a ∧ (0<k → _) ∧ (k=0 → _) at H
  refine ⟨H.1,?_⟩
  by_cases h:0<k
  · exact (H.2.1 h).le.trans (hmax i _)
  · have he : k=0:=by omega
    simpa [he,elapsed] using (show -a≤B by linarith)
#print axioms compact
#print axioms residual
end ConditionalPowers.NormalizedWordOperator
