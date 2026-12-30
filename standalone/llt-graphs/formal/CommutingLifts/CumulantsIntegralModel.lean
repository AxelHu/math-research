module
public import CommutingLifts.CumulantsIntegralAction
public import CommutingLifts.CumulantsIntegralCoordinates

/-!
# Identifying the scalar extension with the original representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants
namespace Grid.Setting
open ColorTable Equiv Matrix Restrictions Coordinate MvPolynomial Stock
open scoped Classical

variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
    [Fintype V] [Fintype C] [Fintype T] [LinearOrder L] [Fintype L]
    {g : Grid V C T} {s : ℕ} (D : g.Setting s)
    (A : Stock V L) (K : Type*) [CommRing K] [IsDomain K] [UniqueFactorizationMonoid K]

open TensorProduct Integral
attribute [local instance] ChainWeight.partType ChainWeight.cellType
variable (d : ℕ)

/-- An integral form for the very representation used to prove Schur positivity,
including compatibility with the canonical images of every integral class. -/
theorem integral_model :
    ∃ e : (K ⊗[ℤ] D.RSpace d ℤ) ≃ₗ[K] D.RSpace d K,
      (∀ x, e (1 ⊗ₜ[ℤ] D.quotient d (standard V) ℤ x) =
        D.quotient d (standard V) K (System.change (D.w (standard V)) d K x)) ∧
      ∀ (σ : Perm V) v, e ((D.rep d ℤ σ).baseChange K v) = D.rep d K σ (e v) := by
  let W := D.w (standard V)
  let F := D.F (standard V) ℤ
  let G := D.F (standard V) K
  have hd (x : System.Term W d ℤ s) :=
    F.extend_diff G W d (D.scalar_T (standard V) K) (g.grade _ _ _ D.ok)
      (g.grade _ _ _ D.ok) x
  obtain ⟨_,a,ha,hσ⟩ := D.base_change d K
  obtain ⟨b,hb⟩ := Integral.coordinates_quotient (F.diff W d s) (G.diff W d s) hd
  refine ⟨a.symm.trans b,?_,?_⟩
  · intro x
    rw [LinearEquiv.trans_apply,← LinearMap.baseChange_tmul,← ha,a.symm_apply_apply,hb,
      coordinates_tmul,one_smul]
    rfl
  · intro σ v
    obtain ⟨t,rfl⟩ := a.surjective v
    obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ t
    rw [← hσ,LinearEquiv.trans_apply,LinearEquiv.trans_apply,a.symm_apply_apply,
      a.symm_apply_apply,hb,hb]
    have hact := coordinates_natural (D.gradedMap d (act_nat ℤ σ) (s+1))
      (D.gradedMap d (act_nat K σ) (s+1)) (D.scalar_graded K d σ (s+1)) u
    rw [hact]
    exact (D.on_class d (act_nat K σ) _).symm

end Grid.Setting

end Cumulants

end
end CommutingLifts
