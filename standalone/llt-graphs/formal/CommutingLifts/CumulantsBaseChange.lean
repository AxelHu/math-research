module
public import CommutingLifts.CumulantsSplitting

/-!
# Arbitrary coefficient rings for the integral relative complex
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open LinearMap TensorProduct
open scoped Classical

attribute [local instance] ChainWeight.partType ChainWeight.cellType

variable {s : ℕ} {I : Type*} [LinearOrder I] [Fintype I] (F : System ℤ s I)
    (w : Part s → I → ℕ) (d : ℕ) (h : F.Graded w)

theorem consecutive (h : F.Graded w) (i : ℕ) (hi : i < s) :
    Function.Exact (F.diff w d i) (F.diff w d (i+1)) := by
  intro v
  constructor
  · intro hv
    obtain ⟨u,hu⟩ := F.below w d h i hi v hv
    exact ⟨u,hu.symm⟩
  · rintro ⟨u,rfl⟩
    exact (F.finiteComplex w d h).dd i u

/-- No flatness assumption on A. The last cokernel is unchanged
except for extension of scalars, via the canonical quotient map. -/
theorem universal (h : F.Graded w) (A : Type*) [CommRing A] :
    (∀ i, i < s → Function.Exact ((F.diff w d i).baseChange A)
        ((F.diff w d (i+1)).baseChange A)) ∧
      ∃ e : ((A ⊗[ℤ] Term w d ℤ (s+1)) ⧸ ((F.diff w d s).baseChange A).range)
          ≃ₗ[A] A ⊗[ℤ] F.Top w d,
        ∀ v, e (Submodule.Quotient.mk v) = (F.diff w d s).range.mkQ.baseChange A v := by
  let := (F.lattice w d h).2
  refine ⟨?_,Integral.quotient _ A⟩
  intro i hi
  by_cases he : i+1 < s
  · exact Integral.extend _ _ _ (F.consecutive w d h i hi) (F.consecutive w d h _ he) A
  have hi' : i+1 = s := by omega
  have hf : Module.Free ℤ (Term w d ℤ (i+1+1) ⧸ (F.diff w d (i+1)).range) := by
    rw [hi']
    exact (F.lattice w d h).2
  exact Integral.extend _ _ (F.diff w d (i+1)).range.mkQ
    (F.consecutive w d h i hi) (exact_iff.mpr (Submodule.ker_mkQ _)) A

end Restrictions.System


namespace Grid.Setting
open Restrictions Stock TensorProduct LinearMap
open scoped Classical
variable {V C T : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s : ℕ}
    (D : g.Setting s) (d : ℕ)

abbrev differential (i : ℕ) :=
  (D.F (standard V) ℤ).diff (D.w (standard V)) d i

/-- The canonical isomorphism on top commutes with the permutation action. -/
theorem base_change (A : Type*) [CommRing A] :
    (∀ i, i < s → Function.Exact ((D.differential d i).baseChange A)
      ((D.differential d (i+1)).baseChange A)) ∧
    ∃ e : ((A ⊗[ℤ] System.Term (D.w (standard V)) d ℤ (s+1)) ⧸
        ((D.differential d s).baseChange A).range) ≃ₗ[A] A ⊗[ℤ] D.RSpace d ℤ,
      (∀ v, e (Submodule.Quotient.mk v) = (D.quotient d (standard V) ℤ).baseChange A v) ∧
      ∀ (σ : Equiv.Perm V) v, e (Submodule.Quotient.mk
          ((D.gradedMap d (act_nat ℤ σ) (s+1)).baseChange A v)) =
        (D.rep d ℤ σ).baseChange A (e (Submodule.Quotient.mk v)) := by
  obtain ⟨hex,e,he⟩ := (D.F (standard V) ℤ).universal _ d
    (g.grade _ D.c D.b D.ok) A
  refine ⟨hex,e,he,?_⟩
  intro σ v
  rw [he,he]
  have hl : (D.quotient d (standard V) ℤ).comp (D.gradedMap d (act_nat ℤ σ) (s+1)) =
      (D.rep d ℤ σ).comp (D.quotient d (standard V) ℤ) :=
    LinearMap.ext (fun u => (D.on_class d (act_nat ℤ σ) u).symm)
  have hr := congrArg (LinearMap.baseChange A) hl
  rw [baseChange_comp,baseChange_comp] at hr
  exact LinearMap.congr_fun hr v

end Grid.Setting

end Cumulants

end
end CommutingLifts
