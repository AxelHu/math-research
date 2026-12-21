import CutOverlaps.RawSlots
import CutOverlaps.GuardSlots

/-! The hidden and visible readings together are exactly the raw
word. The hidden letters in the guards are strictly internal and
skip at least the first complete word of each guard. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

variable {A : Type*} {ℓ : ℕ} {x y : Path A}

theorem pieces_iff (hℓ : 0 < ℓ) (m : ℕ) :
    block 0 (m*ℓ) x = block 0 (m*ℓ) y ↔
      ∀ j : Fin m, groupWords ℓ x j.val = groupWords ℓ y j.val := by
  constructor
  · intro e j
    funext i
    have lt : j.val*ℓ+i.val < m*ℓ := by
      have h := Nat.mul_le_mul_right ℓ j.isLt
      rw [Nat.succ_mul] at h
      omega
    simpa [block,groupWords] using congrFun e ⟨_,lt⟩
  · intro e
    funext i
    have h : i.val / ℓ < m := (Nat.div_lt_iff_lt_mul hℓ).mpr i.isLt
    have id : i.val / ℓ * ℓ + i.val % ℓ = i.val := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have eq := congrFun (e ⟨_,h⟩) ⟨_,Nat.mod_lt i.val hℓ⟩
    simpa only [block,groupWords,Nat.cast_zero,zero_add,←Nat.cast_mul,←Nat.cast_add,id] using eq

theorem raw_iff (hℓ : 0 < ℓ) (n : ℕ) :
    block 0 (rawLength ℓ n) x = block 0 (rawLength ℓ n) y ↔
      chosen ℓ n x = chosen ℓ n y ∧ surroundings ℓ n x = surroundings ℓ n y := by
  rw [rawLength,pieces_iff hℓ]
  constructor
  · intro e
    constructor
    · simpa only [chosen,centerMap,Function.comp_apply,shift,zero_add]
        using e ⟨n,by omega⟩
    · funext j
      have b := position.mp j.property
      have a : (j.val+n).toNat < 2*n+1 := by omega
      have id : ((j.val+n).toNat:ℤ) = j.val+n := by omega
      simpa only [surroundings,centerMap,Function.comp_apply,neighbors,shift,id]
        using e ⟨_,a⟩
  · rintro ⟨hx,hv⟩ j
    by_cases h : j.val = n
    · simpa only [chosen,centerMap,Function.comp_apply,shift,zero_add,h] using hx
    · have a : (j.val:ℤ)-n ∈ positions n := position.mpr (by omega)
      simpa only [surroundings,centerMap,Function.comp_apply,neighbors,shift,sub_add_cancel]
        using congrFun hv ⟨_,a⟩

theorem raw_pos (hℓ : 0 < ℓ) (n : ℕ) : 0 < rawLength ℓ n := Nat.mul_pos (by omega) hℓ

theorem window_iff (hℓ : 0 < ℓ) (n m : ℕ) :
    block 0 (m*rawLength ℓ n) x = block 0 (m*rawLength ℓ n) y ↔
      window (shift (rawLength ℓ n)) (chosen ℓ n) m x =
        window (shift (rawLength ℓ n)) (chosen ℓ n) m y ∧
      window (shift (rawLength ℓ n)) (surroundings ℓ n) m x =
        window (shift (rawLength ℓ n)) (surroundings ℓ n) m y := by
  have e (z : Path A) (j : Fin m) : groupWords (rawLength ℓ n) z j.val =
      block 0 (rawLength ℓ n) ((shift (rawLength ℓ n))^[j.val] z) := by
    funext i
    rw [shift_iterate]
    simp [block,groupWords,shift,add_comm]
  rw [pieces_iff (raw_pos hℓ n)]
  simp only [e,raw_iff hℓ,forall_and]
  exact and_congr (funext_iff.symm) (funext_iff.symm)

theorem guard_interior {n : ℕ} (hn : 0 < n) (ℓ a K t : ℕ)
    (z : Fin (t+1) × Fin (K*a)) :
    (z.1.val*((K+1)*a)+a)*rawLength ℓ n + ℓ ≤
        (guardSlot a K t z).val*rawLength ℓ n + n*ℓ ∧
      (guardSlot a K t z).val*rawLength ℓ n + n*ℓ + ℓ ≤
        (z.1.val+1)*((K+1)*a)*rawLength ℓ n :=
  interior_after_skip a _ K t z (Nat.le_mul_of_pos_left ℓ hn)
    (by rw [rawLength,Nat.succ_mul]; gcongr; omega)

end CutOverlaps.Slots
