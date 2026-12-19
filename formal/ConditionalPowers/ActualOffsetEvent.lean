import ConditionalPowers.ActualOffsetPotential
import ConditionalPowers.TerminalTupleFiber
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real
open scoped Classical
namespace ConditionalPowers.ActualOffsetEvent
open ActualOffsetPotential
variable {X J U:Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]
  [Fintype U] [MeasurableSpace U] [MeasurableSingletonClass U] {V:ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

omit [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)] in
private theorem trace (par:∀ n,V (n+1)→V n) (g:∀ n,V n→Bool)
    (z:∀ n,V n) (N:ℕ) (hf:∀ n<N,par n (z (n+1))=z n) :
    (count par g N (z N):ℝ)=∑ n∈range N,if g n (z n) then 1 else 0 := by
  induction N with
  | zero=>simp [count]
  | succ n ih=>
    rw [count,hf n (by omega),Nat.cast_add,ih (fun t ht=>hf t (by omega)),sum_range_succ]
    split <;> simp

/-- One offset controls the mass of *terminal tuples*, not just an
abstract last-node array. The last deterministic prefactor is charged
once rather than in every Gaussian row. No cap is assumed for the
retained terminal tuples. -/
theorem bound (μ:Measure X) [IsProbabilityMeasure μ] (T:X→U) (hT:Measurable T)
    (W:∀ n,X→V n) (hw:∀ n,Measurable (W n)) (F:∀ n,U→V n) (par:∀ n,V (n+1)→V n)
    (g:∀ n,(J→V n)→Bool) (H:∀ n,(J→V n)→ℝ)
    (L:ℕ) (C ell m A:ℝ) (hC:0≤C) (he:0≤ell) (hA:0≤A) (hH:∀ n v,0≤H n v)
    (hH₀:∀ v,H 0 v≤1) (hT':∀ x,F L (T x)=W L x)
    (E:Finset (J→U)) (hf:∀ z∈E,(∏ j,μ.real (T ⁻¹' {z j}))≠0 →
      ∀ n<L,∀ j,par n (F (n+1) (z j))=F n (z j))
    (hgood:∀ z∈E,(∏ j,μ.real (T ⁻¹' {z j}))≠0 →
      m≤∑ n∈range L,if g n (fun j=>F n (z j)) then (1:ℝ) else 0)
    (hend:∀ z∈E,(∏ j,μ.real (T ⁻¹' {z j}))≠0 → 1≤A*H L (fun j=>F L (z j)))
    (hrow:∀ n<L,∀ v:J→V n,(∑ w:J→V (n+1) with (fun j=>par n (w j))=v,(∏ j,μ.real (W (n+1) ⁻¹' {w j}))*H (n+1) w)
      ≤C*exp (-ell*(if g n v then 1 else 0))*(∏ j,μ.real (W n ⁻¹' {v j}))*H n v) :
    (∑ z∈E,∏ j,μ.real (T ⁻¹' {z j}))≤A*C^L*exp (-ell*m) := by
  classical
  let p:=fun n (v:J→V n)=>∏ j,μ.real (W n ⁻¹' {v j})
  let P:=fun n (w:J→V (n+1)) j=>par n (w j)
  have hp n v:0≤p n v:=prod_nonneg (fun _ _=>measureReal_nonneg)
  have hinit:(∑ v,p 0 v*H 0 v)≤1:=by
    have ht:(∑ i:V 0,μ.real (W 0 ⁻¹' {i}))=1:=by
      simpa only [Finset.coe_univ,Set.preimage_univ,probReal_univ] using (sum_measureReal_preimage_singleton (μ:=μ) (f:=W 0) univ (fun _ _=>hw 0 (measurableSet_singleton _)) (fun _ _=>measure_ne_top _ _))
    have hsum:(∑ v,p 0 v)=1:=by
      dsimp only [p];rw [←Fintype.prod_sum (fun (_:J) i=>μ.real (W 0 ⁻¹' {i}))];simp [ht]
    exact (sum_le_sum (fun v _=>mul_le_of_le_one_right (hp _ _) (hH₀ v))).trans_eq hsum
  let S:=univ.filter (fun v:J→V L=>m≤(count P g L v:ℝ))
  apply (TerminalTupleFiber.group_bound μ T hT (W L) (F L) hT' E S (fun v=>A*H L v)
    (fun v=>mul_nonneg hA (hH _ _)) ?_).trans
  · exact ActualOffsetPotential.tilted P g p H L C ell hC he hp hH hinit (fun n hn v=>by
      convert hrow n hn v using 1
      all_goals first | rfl | (apply sum_congr ?_ (fun _ _=>rfl);ext w;simp [P])) m A hA (fun v=>A*H L v) (fun _=>le_rfl)
  intro z hz hm
  refine ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,hend z hz hm⟩
  have e:=trace P g (fun n j=>F n (z j)) L (fun n hn=>funext (hf z hz hm n hn))
  rw [e];exact hgood z hz hm
#print axioms bound
end ConditionalPowers.ActualOffsetEvent
