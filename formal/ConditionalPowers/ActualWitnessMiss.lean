import ConditionalPowers.StoppedHistoryTests
import ConditionalPowers.NodeTestMass
import Mathlib.Tactic
noncomputable section
open Real Finset MeasureTheory Set
open scoped Classical
namespace ConditionalPowers.ActualWitnessMiss
open RealStopTree HistoryConcentration StoppedHistoryTests NodeTestMass
variable {X:Type*} [MeasurableSpace X] {V:ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

/-- Under the actual full law conditioned on one final cell, predictable
witnesses cannot miss at half of many activated histories. No division
by the probability of a rare final cell is used in this bound. -/
theorem misses (μ:Measure X) [IsProbabilityMeasure μ] (W:∀ n,X→V n) (hw:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (act:∀ n,V n→Bool) (miss:∀ n,V n→V (n+1)→Bool) (N:ℕ) (γ:ℝ)
    (hoff:∀ n i,act n i=false → ∀ j,miss n i j=false)
    (hrow:∀ n<N,∀ i,act n i=true →
      μ.real ((W n ⁻¹' {i})∩{x|miss n i (W (n+1) x)=true})≤(1/4:ℝ)*weight μ W n i) :
    let t:=log 2
    let a:=log (1+(1:ℝ)/4*(exp t-1))
    let active:=fun x=>∑ n∈range N,bit (act n (W n x))
    let missed:=fun x=>∑ n∈range N,bit (miss n (W n x) (W (n+1) x))
    μ.real {x|γ*N≤active x ∧ active x/2≤missed x}≤exp (-(t/2-a)*γ*N) := by
  intro t a active missed
  let g:=fun n i j=>t*bit (miss n i j)-a*bit (act n i)
  have ht:0≤t:=log_nonneg (by norm_num)
  have hta:0≤t/2-a:=deficient_log_margin.le
  let q:=(1+(1:ℝ)/4*(exp t-1))
  have hq:0<q:=by dsimp [q,t];rw [exp_log (by norm_num : 0<(2:ℝ))];norm_num
  have h:=StoppedHistoryTests.tail μ W hw par href g N 1 ((t/2-a)*γ*N) zero_le_one (by
    intro n hn i
    cases eq:act n i with
    | false=>simp only [g,hoff n i eq,eq,bit,Bool.false_eq_true,if_false,mul_zero,sub_zero,exp_zero,mul_one,one_mul,
        fiber_sum μ W hw par href,le_refl]
    | true=>
      simp only [g,eq,bit,if_true,mul_one,sub_eq_add_neg,exp_add,←mul_assoc,←sum_mul]
      have HH:=NodeTestMass.binary μ W hw par href n i (miss n i) t (1/4) ht (hrow n hn i eq)
      calc
        _ ≤ (q*weight μ W n i)*exp (-a) :=mul_le_mul_of_nonneg_right HH (exp_pos _).le
        _ = _ := by rw [exp_neg,show exp a=q from exp_log hq];field_simp)
  refine (measureReal_mono (μ:=μ) (s₂:={x | (t/2-a)*γ*N≤∑ n∈range N,g n (W n x) (W (n+1) x)}) ?_ (measure_ne_top _ _)).trans (h.trans_eq ?_)
  · intro x hx
    change (t/2-a)*γ*N≤∑ n∈range N,(t*bit (miss n (W n x) (W (n+1) x))-a*bit (act n (W n x)))
    rw [sum_sub_distrib,←mul_sum,←mul_sum]
    change _≤t*missed x-a*active x
    have h₁:=mul_le_mul_of_nonneg_left hx.1 hta
    have h₂:=mul_le_mul_of_nonneg_left hx.2 ht
    linarith
  · rw [one_pow,one_mul];congr 1;ring
#print axioms misses
end ConditionalPowers.ActualWitnessMiss
