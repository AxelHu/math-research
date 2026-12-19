import ConditionalPowers.RealPathWeights
import ConditionalPowers.Histories
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Real
open scoped Classical
namespace ConditionalPowers.StoppedHistoryTests
open RealStopTree RealPathWeights
variable {X:Type*} [MeasurableSpace X] {V:ℕ→Type*}
 [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

/-- A child grouping can be done with unnormalized original masses;
zero-probability parents do not require a convention for their rows. -/
theorem grouped {a b:Type*} [Fintype a] [Fintype b] (parent:b→a) (f:a→b→ℝ) :
    (∑ j,f (parent j) j)=∑ i,∑ j with parent j=i,f i j := by
  classical
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp

omit [MeasurableSpace X] [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)] in
theorem trace (W:∀ n,X→V n) (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (g:∀ n,V n→V (n+1)→ℝ) (N:ℕ) (x:X) :
    total par g N (W N x)=∑ n∈range N,g n (W n x) (W (n+1) x) := by
  induction N with
  | zero=>simp [total]
  | succ N ih=>rw [total,href,ih,sum_range_succ]

/-- Conditional row budget on the real refining partitions controls the
measure of the actual address event, for arbitrary finite horizons and
heterogeneous alphabets. Tests may depend on the prescribed terminal cell
and the entire actual history. -/
theorem tail (μ:Measure X) [IsProbabilityMeasure μ] (W:∀ n,X→V n) (hm:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x) (g:∀ n,V n→V (n+1)→ℝ)
    (N:ℕ) (B q:ℝ) (hB:0≤B)
    (hrow:∀ n<N,∀ i:V n,(∑ j with par n j=i,weight μ W (n+1) j*exp (g n i j))≤B*weight μ W n i) :
    μ.real {x | q≤∑ n∈range N,g n (W n x) (W (n+1) x)}≤B^N*exp (-q) := by
  classical
  let z:=total par g
  have H (k:ℕ) (hk:k≤N) : ∑ i,weight μ W k i*exp (z k i)≤B^k := by
    induction k with
    | zero=>
      have hh:=sum_measureReal_preimage_singleton (μ:=μ) (f:=W 0) univ (fun _ _=>hm _ (measurableSet_singleton _))
      simpa [weight,z,total] using hh.le
    | succ k ih=>
      have he (j:V (k+1)) : weight μ W (k+1) j*exp (z (k+1) j)=exp (z k (par k j))*
          (weight μ W (k+1) j*exp (g k (par k j) j)) := by
        change _*exp (z k (par k j)+g k (par k j) j)=_
        rw [exp_add];ring
      simp_rw [he]
      rw [grouped (par k) (fun i j=>exp (z k i)*(weight μ W (k+1) j*exp (g k i j)))]
      simp_rw [←mul_sum]
      calc
        _ ≤ ∑ i, exp (z k i)*(B*weight μ W k i) := sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hrow k (by omega) i) (exp_pos _).le
        _ = B*∑ i,weight μ W k i*exp (z k i) := by rw [mul_sum];apply sum_congr rfl;intros;ring
        _ ≤ B*(B^k) := mul_le_mul_of_nonneg_left (ih (by omega)) hB
        _ = _ := by ring
  let S:=univ.filter (fun i:V N=>q≤z N i)
  have he:{x | q≤∑ n∈range N,g n (W n x) (W (n+1) x)}=W N ⁻¹' (S:Set _) := by
    ext x
    change _ ↔ W N x∈S
    simp [S,z,trace W par href]
  rw [he,←sum_measureReal_preimage_singleton S (fun _ _=>hm _ (measurableSet_singleton _))]
  exact ConditionalPowers.filtered_paths (weight μ W N) (z N) (fun _=>measureReal_nonneg) S
    (fun _ hi=>(mem_filter.mp hi).2) (H N le_rfl)
#print axioms tail
end ConditionalPowers.StoppedHistoryTests
