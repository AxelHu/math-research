module
public import CommutingLifts.ModularDefectChange

/-!
# Composition, finite sums and restriction squares in the fiber
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V K L M N : Type*} [Field K] [LinearOrder V] [Fintype V]
    [LinearOrder L] [Fintype L] [LinearOrder M] [Fintype M] [LinearOrder N] [Fintype N]
    {A : Stock V L} {B : Stock V M} {D : Stock V N}
    {P : Matrix B.Word A.Word K} {Q : Matrix D.Word B.Word K}
    {W : Board V}

namespace Lift

variable (F : Frame (W.spl A K) (W.deg A)) (G : Frame (W.spl B K) (W.deg B))
    (H : Frame (W.spl D K) (W.deg D)) (z : V → K)

theorem identity {R : Matrix A.Word A.Word K} (h : A.Natural A R) (he : R = 1)
    (u : A.Word → K) : atFiber F F z h u = u := by
  let U : A.Word → Pol V K := fun i => C (u i)
  have hu : valAt z U = u := valAt_C _ _
  have eq : shift F F h *ᵥ U = U := by
    apply F.regular
    rw [step,he]
    have e : (1 : Matrix A.Word A.Word K).map (C : K →+* Pol V K) = 1 := by
      exact map_one (C : K →+* Pol V K).mapMatrix
    rw [e,one_mulVec]
  rw [← hu,value,eq]

theorem compose {R : Matrix D.Word A.Word K}
    (hr : A.Natural D R) (hq : B.Natural D Q) (hp : A.Natural B P) (he : R = Q*P)
    (u : A.Word → K) :
    atFiber F H z hr u = atFiber G H z hq (atFiber F G z hp u) := by
  let U : A.Word → Pol V K := fun i => C (u i)
  have hu : valAt z U = u := valAt_C _ _
  rw [← hu,value,value,value]
  apply congrArg
  apply H.regular
  rw [step,step,step,he,Matrix.map_mul,mulVec_mulVec _ (Q.map C)]

theorem collect {ι : Type*} [Fintype ι] {R : ι → Matrix B.Word A.Word K}
    (hp : A.Natural B P) (hr : ∀ i, A.Natural B (R i)) (he : P = ∑ i, R i)
    (u : A.Word → K) :
    atFiber F G z hp u = ∑ i, atFiber F G z (hr i) u := by
  let U : A.Word → Pol V K := fun i => C (u i)
  have hu : valAt z U = u := valAt_C _ _
  have e : shift F G hp *ᵥ U = ∑ i, shift F G (hr i) *ᵥ U := by
    apply G.regular
    have em : (∑ i, R i).map (C : K →+* Pol V K) = ∑ i, (R i).map C := by
      apply Matrix.ext
      intro i j
      rw [Matrix.map_apply,Matrix.sum_apply,map_sum,Matrix.sum_apply]
      rfl
    rw [step,he,em,Matrix.sum_mulVec,Matrix.mulVec_sum]
    exact sum_congr rfl fun i _ => (step F G (hr i) U).symm
  rw [← hu,value,e]
  simp_rw [value]
  funext i
  rw [Finset.sum_apply,valAt,Function.comp_apply, Finset.sum_apply,map_sum]
  rfl

variable {Y : Board V} (F' : Frame (Y.spl A K) (Y.deg A))
    (G' : Frame (Y.spl B K) (Y.deg B))

theorem square (h : A.Natural B P) (U : Matrix A.Word A.Word (Pol V K))
    (T : Matrix B.Word B.Word (Pol V K)) (r : Pol V K)
    (hu : ∀ v, F'.F *ᵥ U *ᵥ v = r • F.F *ᵥ v)
    (ht : ∀ v, G'.F *ᵥ T *ᵥ v = r • G.F *ᵥ v) (u : A.Word → K) :
    atFiber F' G' z h (fiber z U u) = fiber z T (atFiber F G z h u) := by
  let v : A.Word → Pol V K := fun i => C (u i)
  have hv : valAt z v = u := valAt_C _ _
  rw [← hv,← valAt_mulVec,value,value,← valAt_mulVec]
  apply congrArg
  apply G'.regular
  rw [step,hu,ht,step,mulVec_smul]

end Lift

end Board

end ModularDefect

end
end CommutingLifts
