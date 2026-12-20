import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Tactic
noncomputable section
open Real MeasureTheory Set
namespace ConditionalPowers.OriginalCanonicalCodes
variable {A X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def tail (z:ℕ→A) (n:ℕ):A:=z (n+1)
def term (L:A→X→L[ℝ]X) (b:A→X):ℕ→(ℕ→A)→X
  | 0,z=>b (z 0)
  | n+1,z=>L (z 0) (term L b n (tail z))
def code (L:A→X→L[ℝ]X) (b:A→X) (z:ℕ→A):X:=∑' n,term L b n z
theorem bound (L:A→X→L[ℝ]X) (b:A→X) {q B:ℝ} (hq:0≤q)
    (hL:∀ i x,‖L i x‖≤q*‖x‖) (hb:∀ i,‖b i‖≤B) (n:ℕ) (z:ℕ→A):‖term L b n z‖≤q^n*B:=by
  induction n generalizing z with
  | zero=>simpa [term] using hb (z 0)
  | succ n ih=>
    refine (hL _ _).trans ((mul_le_mul_of_nonneg_left (ih (tail z)) hq).trans_eq ?_)
    rw [pow_succ];ring
variable [TopologicalSpace A] [DiscreteTopology A]
theorem continuous_term (L:A→X→L[ℝ]X) (b:A→X) (n:ℕ):Continuous (term L b n):=by
  have ct:Continuous (tail (A:=A)):=continuous_pi fun j=>continuous_apply _
  induction n with
  | zero=>exact continuous_of_discreteTopology.comp (continuous_apply 0)
  | succ n ih=>exact (continuous_of_discreteTopology.comp (continuous_apply 0) : Continuous (fun z:ℕ→A=>L (z 0))).clm_apply (ih.comp ct)
theorem system [CompleteSpace X] [Fintype A] (L:A→X→L[ℝ]X) (b:A→X) {q:ℝ} (hq:0≤q) (small:q<1)
    (hL:∀ i x,‖L i x‖≤q*‖x‖):Continuous (code L b) ∧ ∀ z,code L b z=b (z 0)+L (z 0) (code L b (tail z)):=by
  let B:=∑ i,‖b i‖
  have hb (i):‖b i‖≤B:=Finset.single_le_sum (f:=fun j=>‖b j‖) (fun j _=>norm_nonneg _) (Finset.mem_univ i)
  have sum:Summable (fun n:ℕ=>q^n*B):=(summable_geometric_of_lt_one hq small).mul_right B
  have h (z:ℕ→A):Summable (fun n=>term L b n z):=sum.of_norm_bounded fun n=>bound L b hq hL hb n z
  refine ⟨continuous_tsum (continuous_term L b) sum (bound L b hq hL hb),?_⟩
  intro z;change (∑' n,term L b n z)=_
  rw [(h z).tsum_eq_zero_add,code,(L (z 0)).map_tsum (h (tail z))];rfl
#print axioms system
end ConditionalPowers.OriginalCanonicalCodes
