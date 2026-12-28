module
public import CommutingLifts.CollisionsLocalLLT

/-!
# Reading each inventory through the regular representation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Stock Cumulants.Restrictions
open Equiv Matrix Module Finset
open scoped Classical

namespace Regular
open Split

variable {K V W T C L : Type*} [Field K] [LinearOrder V] [LinearOrder W]
    [Fintype V] [Fintype W] [LinearOrder L] [Fintype L]


section
variable {X Y R : Type*} [CommRing R]

def along (R : Type*) [CommRing R] (f : Y → X) : Matrix Y X R :=
  Matrix.of fun y x => if f y = x then 1 else 0

theorem along_apply [Fintype X] (f : Y → X) (v : X → R) (y : Y) :
    ((along R f) *ᵥ v) y = v (f y) := by
  simp only [along,Matrix.mulVec,dotProduct,Matrix.of_apply,ite_mul,one_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true]

theorem paired [Fintype X] [Fintype Y] (f : Y → X) (hf : Function.Injective f) (v : Y → R) :
    (along R f) *ᵥ ((along R f)ᵀ *ᵥ v) = v := by
  funext y
  rw [along_apply,mulVec,dotProduct,sum_eq_single_of_mem y (mem_univ _)]
  · simp [along]
  · intro z _ hz
    simp [along,hf.eq_iff,hz]

end

def view (w : V → L) (σ : Std V) : Word V L :=
  word (w ∘ (standard V).read σ)

omit [LinearOrder V] [Fintype V] [LinearOrder L] [Fintype L] in
theorem view_std (w : V → L) (σ : Perm V) :
    view w (std V σ) = word (w ∘ σ) := rfl

omit [LinearOrder V] [Fintype V] [LinearOrder L] [Fintype L] in
theorem view_injective {w : V → L} (h : Function.Injective w) :
    Function.Injective (view w) := by
  intro x y e
  apply Subtype.ext
  apply congrArg toLex
  funext i
  exact h (congrArg (fun u => raw u i) e)

def pull (K : Type*) [Field K] (w : V → L) := along K (view w)

omit [LinearOrder V] [Fintype V] [LinearOrder L] [Fintype L] in
theorem pull_nat (K : Type*) [Field K] (w : V → L) :
    (Stock.all V L).Natural (standard V) (pull K w) := by
  intro π y x
  have h : view w ((standard V).act y π) = (Stock.all V L).act x π ↔ view w y = x :=
    ((Stock.all V L).orbit π).injective.eq_iff (a := view w y) (b := x)
  simp [pull,along,h]

omit [LinearOrder V] [Fintype V] [LinearOrder L] [Fintype L] in
theorem push_nat (K : Type*) [Field K] (w : V → L) :
    (standard V).Natural (Stock.all V L) (pull K w)ᵀ :=
  fun π y x => pull_nat K w π x y

omit [LinearOrder L] in
theorem at_word (w : V → L) (v : Word V L → K) (σ : Perm V) :
    (pull K w *ᵥ v) (std V σ) = v (word (w ∘ σ)) :=
  along_apply (view w) v _

omit [LinearOrder L] in
theorem pull_push {w : V → L} (h : Function.Injective w) (x : Std V → K) :
    (pull K w) *ᵥ ((pull K w)ᵀ *ᵥ x) = x :=
  paired _ (view_injective h) x

end Regular

end Collisions

end
end CommutingLifts
