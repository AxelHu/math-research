module
public import CommutingLifts.CollisionsOrbitSum

/-!
# Simultaneous operators on all alphabets from permutations of the positions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

universe u
/-- A finite weighted sum of bijections of the boxes, independent of the alphabet. -/
structure Motion (V W : Type u) (K : Type*) where
  J : Type u
  [finite : Fintype J]
  wt : J → K
  slot : J → V ≃ W

attribute [instance] Motion.finite

namespace Motion
open Split Regular

variable {V W Z : Type u} {K T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]


def onWords (M : Motion V W K) (L : Type*) :
    Matrix (Word W L) (Word V L) K :=
  ∑ j : M.J, M.wt j • along K (fun y => word (raw y ∘ M.slot j))

def entryAt (e f : V ≃ W) (σ : Std W) : Std V :=
  std V ((f.trans ((std W).symm σ)).trans e.symm)

def mat (M : Motion V W K) (e : V ≃ W) :
    Matrix (Std W) (Std V) K :=
  ∑ j : M.J, M.wt j • along K (entryAt e (M.slot j))

variable (M : Motion V W K) (e : V ≃ W)

omit [LinearOrder L] [Fintype W] [LinearOrder W] in
theorem apply (v : Word V L → K) (y : Word W L) :
    (M.onWords L *ᵥ v) y = ∑ j : M.J, M.wt j * v (word (raw y ∘ M.slot j)) := by
  simp only [onWords,Matrix.sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,
    along_apply,smul_eq_mul]

omit [Fintype W] [LinearOrder W] in
theorem eval (x : Std V → K) (τ : Perm W) :
    (M.mat e *ᵥ x) (std W τ) =
      ∑ j : M.J, M.wt j * x (std V (((M.slot j).trans τ).trans e.symm)) := by
  simp only [mat,Matrix.sum_mulVec,smul_mulVec,Finset.sum_apply,Pi.smul_apply,
    along_apply,entryAt,symm_apply_apply,smul_eq_mul]

omit [LinearOrder L] in
theorem commute (v : Word V L → K) (w : W → L) :
    pull K w *ᵥ (M.onWords L *ᵥ v) = M.mat e *ᵥ (pull K (w ∘ e) *ᵥ v) := by
  funext σ
  obtain ⟨τ,rfl⟩ := (std W).surjective σ
  rw [at_word,M.apply,M.eval]
  apply sum_congr rfl
  intro j _
  rw [at_word]
  congr 3
  funext i
  simp [raw,word]
  rfl

end Motion

end Collisions

end
end CommutingLifts
