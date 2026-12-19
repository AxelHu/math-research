import ConditionalPowers.StoppedHistoryTests
import ConditionalPowers.NodeTestMass
import Mathlib.Tactic
noncomputable section
open Real Finset MeasureTheory Set
open scoped Classical
namespace ConditionalPowers.ActualMarkedHistory
open RealStopTree HistoryConcentration StoppedHistoryTests NodeTestMass
variable {X:Type*} [MeasurableSpace X] {V:ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

/-- The marked-child exception for the real address space, using the
unnormalized node mass hypothesis, true for zero-mass nodes as well. -/
theorem marked (μ:Measure X) [IsProbabilityMeasure μ] (W:∀ n,X→V n) (hw:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (mark:∀ n,V n→V (n+1)→Bool) (N:ℕ) (q τ:ℝ)
    (hrow:∀ n<N,∀ i,μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=true})≤q*weight μ W n i) :
    μ.real {x | τ*N≤∑ n∈range N,bit (mark n (W n x) (W (n+1) x))}≤
      exp (-(log 2*τ-q)*N) := by
  let b:=log 2
  have hb:0≤b:=log_nonneg (by norm_num)
  let g:=fun n i j=>b*bit (mark n i j)
  have h:=tail μ W hw par href g N (exp q) (b*(τ*N)) (exp_pos _).le (by
    intro n hn i
    apply (NodeTestMass.binary μ W hw par href n i (mark n i) b q hb (hrow n hn i)).trans
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    dsimp only [b];rw [exp_log (by norm_num : 0<(2:ℝ))]
    linarith only [Real.add_one_le_exp q])
  refine (measureReal_mono (μ:=μ) (s₂:={x | b*(τ*N)≤∑ n∈range N,g n (W n x) (W (n+1) x)}) ?_ (measure_ne_top _ _)).trans (h.trans_eq ?_)
  · intro x hx
    change b*(τ*N)≤∑ n∈range N,b*bit (mark n (W n x) (W (n+1) x))
    rw [←mul_sum];exact mul_le_mul_of_nonneg_left hx hb
  · rw [←exp_nat_mul,←exp_add]
    congr 1;dsimp only [b];ring
#print axioms marked
end ConditionalPowers.ActualMarkedHistory
