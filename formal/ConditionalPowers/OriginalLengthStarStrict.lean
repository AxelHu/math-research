import ConditionalPowers.OriginalStarOutputKernels
import ConditionalPowers.OriginalStarMotion
import Mathlib.Tactic
noncomputable section
open Set Function
namespace ConditionalPowers.OriginalLengthStarStrict
open OriginalStarMotion OriginalChartStrictness PhysicalJointRows
variable {X:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
omit [FiniteDimensional ℝ X] in
theorem onto {s:ℕ} (P Q:X→L[ℝ]V s) (c:Fin s→ℝ) (nz:∀ i,c i≠0) (rel:∀ x i,Q x i=c i*P x i)
    (hp:Surjective P):Surjective Q:=by
  intro y
  let v:V s:=(EuclideanSpace.equiv (Fin s) ℝ).symm (fun i=>y i / c i)
  obtain ⟨w,eq⟩:=hp v
  refine ⟨w,?_⟩;ext i;rw [rel,eq];change c i * (y i/c i)=y i;field_simp [nz i]
/-- A nonzero output-wise change of scale preserves both attained cost minima including the augmented row-and-functional test, on every source subspace. -/
theorem dim {ι:Type*} {s:ℕ} (P Q:X→L[ℝ]V s) (c:Fin s→ℝ) (nz:∀ i,c i≠0) (rel:∀ x i,Q x i=c i*P x i)
    (U:ι→Submodule ℝ X) (h:ι→ℝ) (D:(X→L[ℝ](Fin s→ℝ))→ℝ) (J:(X→L[ℝ](Option (Fin s)→ℝ))→ℝ)
    (low:∀ M i,D M≤rk M (U i)+h i) (att:∀ M,∃ i,D M=rk M (U i)+h i)
    (loJ:∀ M i,J M≤rk M (U i)+h i) (attJ:∀ M,∃ i,J M=rk M (U i)+h i):
    let S:=EuclideanTailCap.supMap s
    D (S.comp Q)=D (S.comp P) ∧ (∀ x,Q x=0 ↔ P x=0) ∧ ∀ l:X→L[ℝ]ℝ,J (join (S.comp Q) l)=J (join (S.comp P) l):=by
  intro S
  have ker (x:X):Q x=0 ↔ P x=0:=by
    constructor
    · intro hz;ext i
      have z:c i * P x i=0:=by rw [←rel,hz];rfl
      exact (mul_eq_zero.mp z).resolve_left (nz i)
    · intro hz;ext i;simpa [hz] using rel x i
  have keys (x:X):S.comp Q x=0 ↔ S.comp P x=0:=by
    change (EuclideanSpace.equiv (Fin s) ℝ) (Q x)=0 ↔ (EuclideanSpace.equiv (Fin s) ℝ) (P x)=0
    simpa using ker x
  refine ⟨OriginalStarOutputKernels.cost U h D low att _ _ keys,ker,fun l=>?_⟩
  apply OriginalStarOutputKernels.cost U h J loJ attJ
  intro x;rw [OriginalStarOutputKernels.joined,OriginalStarOutputKernels.joined,keys]
#print axioms onto
#print axioms dim
end ConditionalPowers.OriginalLengthStarStrict
