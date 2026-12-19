import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Tactic
noncomputable section
open Function Set Filter Topology
namespace ConditionalPowers.OriginalCantorCoding
abbrev Addr:=ℕ→Fin 2
def digit (i:Fin 2):ℝ:=i.val
def term (r:ℝ) (n:ℕ) (x:Addr):ℝ:=r^n * digit (x n)
def code (r:ℝ) (x:Addr):ℝ:=(1-r)*∑' n,term r n x
theorem term_bound {r:ℝ} (hr:0≤r) (n:ℕ) (x:Addr):‖term r n x‖≤r^n:=by
  have z:0≤digit (x n):=by dsimp [digit];positivity
  have le:digit (x n)≤1:=by
    have h:(x n).val≤1:=by omega
    dsimp [digit];exact_mod_cast h
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤term r n x from mul_nonneg (pow_nonneg hr _) z)]
  simpa [term] using mul_le_mul_of_nonneg_left le (pow_nonneg hr n)
theorem summable {r:ℝ} (hr:0≤r) (h₁:r<1) (x:Addr):Summable (fun n=>term r n x):=
  Summable.of_norm_bounded (summable_geometric_of_lt_one hr h₁) (fun n=>term_bound hr n x)
theorem continuous {r:ℝ} (hr:0≤r) (h₁:r<1):Continuous (code r):=by
  refine continuous_const.mul (continuous_tsum (fun n=>continuous_const.mul ?_) (summable_geometric_of_lt_one hr h₁) (term_bound hr))
  exact (continuous_of_discreteTopology (f:=digit)).comp (continuous_apply n)
theorem bounds {r:ℝ} (hr:0≤r) (h₁:r<1) (x:Addr):0≤code r x ∧ code r x≤1:=by
  have p:∀ n,0≤term r n x:=fun n=>by dsimp [term,digit];positivity
  have b:=Summable.tsum_le_tsum (fun n=>by simpa [Real.norm_eq_abs,abs_of_nonneg (p n)] using term_bound hr n x) (summable hr h₁ x) (summable_geometric_of_lt_one hr h₁)
  rw [tsum_geometric_of_lt_one hr h₁] at b
  refine ⟨mul_nonneg (by linarith) (tsum_nonneg p),?_⟩
  simpa [code,mul_inv_cancel₀ (sub_ne_zero.mpr h₁.ne')] using mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h₁.le)
def shift (x:Addr):Addr:=fun j=>x (j+1)
/-- Genuine two end similarities, with common contraction r. -/
theorem recur {r:ℝ} (hr:0≤r) (h₁:r<1) (x:Addr):
    code r x=(1-r)*digit (x 0)+r*code r (shift x):=by
  have t:∀ n,term r (n+1) x=r*term r n (shift x):=by intro n;dsimp [term,shift];rw [pow_succ];ring
  change (1-r)*(∑' n,term r n x)=_
  rw [(summable hr h₁ x).tsum_eq_zero_add]
  simp_rw [t]
  rw [tsum_mul_left];simp [term,code];ring
#print axioms continuous
#print axioms bounds
#print axioms recur
end ConditionalPowers.OriginalCantorCoding
