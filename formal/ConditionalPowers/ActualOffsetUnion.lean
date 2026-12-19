import ConditionalPowers.ActualOffsetEvent
import ConditionalPowers.ActualOffsetClock
import ConditionalPowers.ActualGoodRows
import Mathlib.Tactic
noncomputable section
open Set Real Finset MeasureTheory
open scoped Classical
namespace ConditionalPowers.ActualOffsetUnion
open ActualOffsetClock TrueStopHorizon HistoryConcentration
variable {X U:Type*} [MeasurableSpace X] [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U]
  {V:ℝ→Type*} [∀ a,Fintype (V a)] [∀ a,MeasurableSpace (V a)] [∀ a,MeasurableSingletonClass (V a)]
/-- Combine real stopped-prefix Gaussian row estimates on all offsets.
The event is in the actual terminal tuple measure. Retention is tested
on one true address per positive label and all terminal copies must pass.
The final mean penalty and the number of offsets enter only once. -/
theorem bound (μ:Measure X) [IsProbabilityMeasure μ] (T:X→U) (hT:Measurable T)
    (W:∀ a:ℝ,X→V a) (hW:∀ a,Measurable (W a)) (D:∀ a,V a→Prop)
    {q h:ℕ} (hq:0<q) (hh:0<h) (M J C ell A γ:ℝ) (hC:0≤C) (he:0≤ell) (hA:0≤A)
    (H:∀ a,(Fin q→V a)→ℝ) (hH:∀ a v,0≤H a v) (hH₀:∀ a v,H a v≤1)
    (E:Finset (Fin q→U)) :
    let N:=⌊log M/J⌋₊
    let B:=(1-2*γ)*(N:ℝ)/(h:ℝ)-1
    let p:=fun z:Fin q→U=>∏ j,μ.real (T ⁻¹' {z j})
    let G:=fun a (v:Fin q→V a)=>decide ((q:ℝ)/2≤(univ.filter (fun j=>¬D a (v j))).card)
    (∀ z∈E,p z≠0 → ∀ j,∃ x,T x=z j ∧ ∑ n∈range N,bit (decide (D (time J n) (W (time J n) x)))≤γ*N) →
    (∀ r:Fin h,
      let a:=blockTime J r.val h
      let L:=(N-r.val)/h
      ∃ par:∀ n,V (a (n+1))→V (a n),∃ F:∀ n,U→V (a n),
      (∀ n x,par n (W (a (n+1)) x)=W (a n) x) ∧
      (∀ n≤L,∀ x,F n (T x)=W (a n) x) ∧
      (∀ z∈E,p z≠0 → 1≤A*H (a L) (fun j=>F L (z j))) ∧
      (∀ n<L,∀ v:Fin q→V (a n),
        (∑ w:Fin q→V (a (n+1)) with (fun j=>par n (w j))=v,(∏ j,μ.real (W (a (n+1)) ⁻¹' {w j}))*H (a (n+1)) w)
        ≤C*exp (-ell*(if G (a n) v then 1 else 0))*(∏ j,μ.real (W (a n) ⁻¹' {v j}))*H (a n) v)) →
    (∑ z∈E,p z)≤∑ r:Fin h,A*C^((N-r.val)/h)*exp (-ell*B) := by
  classical
  intro N B p G hk hoff
  let F (r:Fin h):= (hoff r).choose_spec.choose
  let par (r:Fin h):=(hoff r).choose
  let E₀:=E.filter (fun z=>p z≠0)
  have ep:(∑ z∈E₀,p z)=∑ z∈E,p z:=sum_filter_of_ne (fun z _ hz=>hz)
  let S:=fun r:Fin h=>E₀.filter (fun z=>B≤∑ n∈range ((N-r.val)/h),
    if G (blockTime J r.val h n) (fun j=>F r n (z j)) then (1:ℝ) else 0)
  have cover z (hz:z∈E₀):∃ r,z∈S r:=by
    obtain ⟨hzE,hp⟩:=mem_filter.mp hz
    choose x hx hcount using hk z hzE hp
    obtain ⟨r,hr⟩:=ActualGoodRows.path hq hh (fun j n=>D (time J n) (W (time J n) (x j))) γ hcount
    refine ⟨r,mem_filter.mpr ⟨hz,hr.trans_eq ?_⟩⟩
    apply sum_congr rfl;intro n hn
    have f (j:Fin q):F r n (z j)=W (blockTime J r.val h n) (x j):=by
      rw [←hx j];exact (hoff r).choose_spec.choose_spec.2.1 n (mem_range.mp hn).le _
    simp only [G,f,decide_eq_true_eq]
    exact congrArg (fun t:ℝ=>if (q:ℝ)/2≤(univ.filter (fun j=>¬D t (W t (x j)))).card then (1:ℝ) else 0) (block_eq J r.val h n).symm
  have bound (r:Fin h):(∑ z∈S r,p z)≤A*C^((N-r.val)/h)*exp (-ell*B):=by
    let a:=blockTime J r.val h
    let L:=(N-r.val)/h
    obtain ⟨hpar,hf,hend,hrow⟩:=(hoff r).choose_spec.choose_spec
    apply ActualOffsetEvent.bound μ T hT (fun n=>W (a n)) (fun n=>hW _) (F r) (par r) (fun n=>G (a n)) (fun n=>H (a n))
      L C ell B A hC he hA (fun n=>hH _) (hH₀ _) (hf L le_rfl) (S r)
    · intro z hz hp n hn j
      obtain ⟨x,hx,_⟩:=hk z (mem_filter.mp (mem_filter.mp hz).1).1 hp j
      rw [←hx];exact (congrArg (par r n) (hf (n+1) (Nat.succ_le_of_lt hn) x)).trans ((hpar n x).trans (hf n hn.le x).symm)
    · intro z hz _;exact (mem_filter.mp hz).2
    · intro z hz hp;exact hend z (mem_filter.mp (mem_filter.mp hz).1).1 hp
    · exact hrow
  have hp z:0≤p z:=prod_nonneg (fun _ _=>measureReal_nonneg)
  rw [←ep]
  calc
    _ ≤ ∑ z∈E₀,∑ r:Fin h,if z∈S r then p z else 0:=by
      apply sum_le_sum;intro z hz;obtain ⟨r,hr⟩:=cover z hz
      exact (if_pos hr).symm.le.trans (single_le_sum (f:=fun r=>if z∈S r then p z else 0) (fun t _=>by dsimp only;split <;> simp [hp]) (mem_univ r))
    _ = ∑ r:Fin h,∑ z∈S r,p z:=by
      rw [sum_comm];apply sum_congr rfl;intro r _
      rw [←sum_filter];congr 1;ext z;simp only [mem_filter,and_iff_right_iff_imp];exact fun hz=>(mem_filter.mp hz).1
    _ ≤ _:=sum_le_sum (fun r _=>bound r)
#print axioms bound
end ConditionalPowers.ActualOffsetUnion
