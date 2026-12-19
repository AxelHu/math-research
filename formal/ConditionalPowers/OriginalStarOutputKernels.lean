import ConditionalPowers.OriginalChartStrictness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic
noncomputable section
open Function Set
namespace ConditionalPowers.OriginalStarOutputKernels
open OriginalChartStrictness PhysicalJointRows
variable {X Y:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
theorem ranks (P Q:X→L[ℝ]Y) (ker:∀ x,P x=0 ↔ Q x=0) (U:Submodule ℝ X):rk P U=rk Q U:=by
  let A:=(P.comp U.subtypeL).toLinearMap
  let B:=(Q.comp U.subtypeL).toLinearMap
  have eq:A.ker=B.ker:=by ext x;exact ker x.val
  have a:=A.finrank_range_add_finrank_ker
  have b:=B.finrank_range_add_finrank_ker
  rw [eq] at a
  change Module.finrank ℝ A.range=Module.finrank ℝ B.range
  omega
/-- The attained source-projection dimension, not just rank on the entire ambient space, is unchanged under any output relabeling preserving the source kernel. -/
theorem cost {ι:Type*} (U:ι→Submodule ℝ X) (h:ι→ℝ) (D:(X→L[ℝ]Y)→ℝ)
    (low:∀ M i,D M≤rk M (U i)+h i) (att:∀ M,∃ i,D M=rk M (U i)+h i) (P Q:X→L[ℝ]Y) (ker:∀ x,P x=0 ↔ Q x=0):D P=D Q:=by
  obtain ⟨i,hi⟩:=att P
  obtain ⟨j,hj⟩:=att Q
  apply le_antisymm
  · rw [hj,←ranks P Q ker];exact low P j
  · rw [hi,ranks P Q ker];exact low Q i
theorem joined {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {s:ℕ} (P:F→L[ℝ](Fin s→ℝ)) (l:F→L[ℝ]ℝ) (x:F):
    join P l x=0 ↔ P x=0 ∧ l x=0:=by
  constructor
  · intro eq
    exact ⟨funext fun i=>congrFun eq (some i),congrFun eq none⟩
  · rintro ⟨a,b⟩;funext i;cases i with
    | none=>exact b
    | some i=>exact congrFun a i
#print axioms ranks
#print axioms cost
#print axioms joined
end ConditionalPowers.OriginalStarOutputKernels
