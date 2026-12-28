module
public import CommutingLifts.ModularDefectColumns

/-!
# Free frames for all inventories of a weighted comparison graph
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv MvPolynomial Matrix Cumulants
namespace Board

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [Field K]
    (A : Stock V L) (W : Board V)

variable [Fintype V] [Fintype L]

theorem elimination (M : Matrix A.Word A.Word (Pol V K))
    (H : ∀ w, Column A K W w (M.col w)) (f : A.Word → Pol V K) (hf : f ∈ W.spl A K) :
    f ∈ LinearMap.range M.mulVecLin := by
  suffices aux : ∀ s : Finset A.Word, ∀ v ∈ W.spl A K,
      (∀ i, i ∉ s → (∀ j ∈ s, i < j) ∧ v i = 0) → v ∈ LinearMap.range M.mulVecLin from
    aux univ f hf (fun _ hi => (hi (mem_univ _)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro v hv hs
    by_cases h : s.Nonempty
    · let w := s.min' h
      have hw : w ∈ s := s.min'_mem _
      have he (i) (hi : i < w) : v i = 0 :=
        (hs i (fun p => hi.not_ge (s.min'_le _ p))).2
      obtain ⟨r,hr⟩ := W.necessary A hv w he
      let u := v - r • M.col w
      have hu : u ∈ W.spl A K := (W.spl A K).sub_mem hv
        ((W.spl A K).smul_mem _ (H w).good)
      have hz : u w = 0 := by
        rw [show u w = v w - r * M.col w w from rfl,(H w).principal, hr,mul_comm,sub_self]
      have p : u ∈ LinearMap.range M.mulVecLin := by
        refine ih (s.erase w) (erase_ssubset hw) u hu ?_
        intro i hi
        by_cases heq : i = w
        · subst i
          exact ⟨fun j hj => lt_of_le_of_ne (s.min'_le _ (mem_erase.mp hj).2)
            (mem_erase.mp hj).1.symm,hz⟩
        obtain ⟨hb,hz'⟩ := hs i (fun p => hi (mem_erase.mpr ⟨heq,p⟩))
        refine ⟨fun k h => hb k (mem_erase.mp h).2,?_⟩
        change v i - r * M.col w i = 0
        rw [hz',(H w).zero i (hb w hw),mul_zero,sub_zero]
      have q : M.col w ∈ LinearMap.range M.mulVecLin :=
        ⟨Pi.single w 1,by rw [mulVecLin_apply,mulVec_single_one]⟩
      simpa only [u,sub_add_cancel] using
        (LinearMap.range M.mulVecLin).add_mem p ((LinearMap.range M.mulVecLin).smul_mem r q)
    · have e : v = 0 := funext fun i => (hs i (fun e => h ⟨i,e⟩)).2
      rw [e]
      exact (LinearMap.range M.mulVecLin).zero_mem

def chooseFrame (R : W.Realization K) : Frame (W.spl A K) (W.deg A) := by
  choose f hf using column A R
  let M : Matrix A.Word A.Word (Pol V K) := Matrix.of fun i j => f j i
  have H (j) : Column A K W j (M.col j) := hf j
  have htri : M.IsLowerTriangular := fun i j h => (H j).zero i h
  refine ⟨M,?_,?_,?_⟩
  · apply Matrix.mulVec_injective_of_det_ne_zero
    rw [Matrix.det_of_isLowerTriangular _ htri]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    change M.col i i ≠ 0
    rw [(H i).principal]
    exact W.lead_ne _
  · intro i j
    rw [zero_add]
    exact (H j).degree i
  · intro f
    refine ⟨fun hv => W.elimination A M H f hv,?_⟩
    rintro ⟨x,rfl⟩
    have h : M *ᵥ x = ∑ i, x i • M.col i := by
      funext j
      rw [Finset.sum_apply]
      apply sum_congr rfl
      exact fun i _ => mul_comm _ _
    rw [h]
    exact (W.spl A K).sum_mem fun i _ => (W.spl A K).smul_mem _ (H i).good

end Board

end ModularDefect

end
end CommutingLifts
