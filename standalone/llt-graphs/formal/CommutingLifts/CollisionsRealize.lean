module
public import CommutingLifts.CollisionsReindex
public import CommutingLifts.CollisionsPromote

/-!
# Realization of every regular intertwiner by weighted bijections of boxes
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
namespace Motion
open Split Regular

variable {V W Z : Type u} {K T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]


open Types Virtual

variable (e : V ≃ W)

omit [LinearOrder V] [Fintype V] [LinearOrder W] [Fintype W] in
theorem permCongr_inv (σ : Perm V) : e.permCongr σ⁻¹ = (e.permCongr σ)⁻¹ :=
  map_inv e.permCongrHom σ

theorem equivariant (M : Motion V W K) :
    (M.mat e).mulVecLin ∈ hom (representation V K) (change e (representation W K)) := by
  intro σ x
  funext y
  obtain ⟨τ,rfl⟩ := (std W).surjective y
  rw [change_apply,translate,mulVecLin_apply,mulVecLin_apply,M.eval,M.eval]
  apply sum_congr rfl
  intro j _
  rw [translate]
  rw [← permCongr_inv]
  congr 4
  ext i
  simp [Equiv.permCongr_apply]

variable (F : (Std V → K) →ₗ[K] (Std W → K))

/-- Choose the row at the identity. Left equivariance then supplies every other row. -/
def operator : Motion V W K where
  J := Perm V
  wt σ := F (Pi.single (std V σ) 1) (std W 1)
  slot σ := σ.trans e

omit [LinearOrder W] [Fintype W] in
theorem identity_row (x : Std V → K) :
    F x (std W 1) =
      ∑ σ : Perm V, F (Pi.single (std V σ) 1) (std W 1) * x (std V σ) := by
  have he : (∑ σ : Perm V, x (std V σ) • (Pi.single (std V σ) 1 : Std V → K)) = x := by
    rw [Equiv.sum_comp (std V) (fun i => x i • (Pi.single i 1 : Std V → K))]
    simp only [← Pi.single_smul',smul_eq_mul,mul_one,univ_sum_single]
  calc
    _ = F (∑ σ : Perm V, x (std V σ) • (Pi.single (std V σ) 1 : Std V → K)) (std W 1) :=
      congrArg (fun u => F u (std W 1)) he.symm
    _ = _ := by simp [map_sum,Finset.sum_apply,mul_comm]

theorem realize (hf : F ∈ hom (representation V K) (change e (representation W K))) (x : Std V → K) :
    (operator e F).mat e *ᵥ x = F x := by
  funext y
  obtain ⟨τ,rfl⟩ := (std W).surjective y
  let σ := e.permCongr.symm τ
  have hs : e.permCongr σ = τ := e.permCongr.apply_symm_apply _
  have hv := congrFun (hf σ⁻¹ x) (std W 1)
  rw [change_apply,translate,permCongr_inv,hs,inv_inv,mul_one,identity_row] at hv
  rw [eval,← hv]
  dsimp only [operator]
  refine sum_congr rfl fun i _ => ?_
  rw [translate,inv_inv]
  congr 4

end Motion

end Collisions

end
end CommutingLifts
