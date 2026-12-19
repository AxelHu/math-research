import ConditionalPowers.PhysicalJointRows
import ConditionalPowers.Ranks
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped RealInnerProductSpace
namespace ConditionalPowers.OriginalRankGate
open PhysicalJointRows
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Adjoining the row of a true kernel unit vector to an onto
observation raises the full rank by one, not merely weakly. -/
theorem joint_onto {k:ℕ} (P:F→L[ℝ]E k) (hs:Surjective P) (v:F) (hv:‖v‖=1) (hk:P v=0):
    Surjective (join ((EuclideanTailCap.supMap k).comp P) (innerSL ℝ v)) := by
  intro z
  obtain ⟨x,hx⟩:=hs ((EuclideanSpace.equiv (Fin k) ℝ).symm (fun j=>z (some j)))
  let d:=z none-innerSL ℝ v x
  refine ⟨x+d • v,?_⟩;funext i;cases i with
  | none=>
    change innerSL ℝ v (x+d • v)=z none
    have e:innerSL ℝ v v=1:=by change ⟪v,v⟫=1;rw [real_inner_self_eq_norm_sq,hv];norm_num
    rw [map_add,map_smul,e,smul_eq_mul,mul_one];dsimp [d];ring
  | some j=>
    change (EuclideanTailCap.supMap k (P (x+d • v))) j=z (some j)
    rw [map_add,map_smul,hk,smul_zero,add_zero,hx]
    exact congrFun ((EuclideanSpace.equiv (Fin k) ℝ).apply_symm_apply _) j

/-- The cited attained rank-plus-cost formula converts two simultaneous
rank tests into the strict source hypothesis of Proposition 4.2. A mere
infimum of strictly larger costs would not justify the strict gap. -/
theorem attained {ι:Type*} (whole:ι) (k:ℕ) (cost:ι→ℝ) (r s:ι→ℕ) (d j:ℝ)
    (hfull:r whole=k) (hjoint:s whole=k+1) (hw:cost whole=0)
    (hproper:∀ i,i≠whole → (k:ℝ)<r i+cost i) (hmono:∀ i,r i≤s i)
    (hmin:∀ i,d≤r i+cost i) (hatt:∃ i,d=r i+cost i) (hjatt:∃ i,j=s i+cost i):
    d=k ∧ (k:ℝ)<j := by
  have hu:=hmin whole
  obtain ⟨i,hi⟩:=hatt
  have low:(k:ℝ)≤d:=by
    by_cases h:i=whole
    · simpa only [h,hfull,hw,add_zero] using hi.ge
    · rw [hi];exact (hproper i h).le
  refine ⟨le_antisymm (by simpa only [hfull,hw,add_zero] using hu) low,?_⟩
  obtain ⟨v,hv⟩:=hjatt
  rw [hv]
  by_cases e:v=whole
  · simp [e,hjoint,hw]
  · have h:(r v:ℝ)≤s v:=by exact_mod_cast (hmono v)
    linarith [hproper v e]
#print axioms joint_onto
#print axioms attained
end ConditionalPowers.OriginalRankGate
