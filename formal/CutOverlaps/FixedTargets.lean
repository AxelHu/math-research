import CutOverlaps.SlotReadout

/-! Resampling any subset of the marked guard slots leaves every
target spelling fixed, even when the unmarked readings and the
visible neighbours are the only data kept fixed. -/

noncomputable section
open MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

def targetSlot (a K t : ℕ) (j : Fin (t+2)) (i : Fin a) : Fin (slots a K t) :=
  ⟨j.val*((K+1)*a)+i.val,by
    have u := Nat.mul_le_mul_right ((K+1)*a) (show j.val ≤ t+1 by omega)
    unfold slots
    omega⟩

theorem not_marked (a K t : ℕ) (j : Fin (t+2)) (i : Fin a) :
    targetSlot a K t j i ∉ guardSlots a K t := by
  intro h
  obtain ⟨z,_,hz⟩ := Finset.mem_image.mp h
  have e := congrArg Fin.val hz
  simp only [targetSlot,guardSlot] at e
  rcases le_or_gt j.val z.1.val with b|b
  · have u := Nat.mul_le_mul_right ((K+1)*a) b
    omega
  · have u := Nat.mul_le_mul_right ((K+1)*a) b
    rw [Nat.succ_mul] at u
    have equal : (K+1)*a = K*a+a := by ring
    omega

variable {A : Type*} {ℓ n a K t : ℕ} {x y : Path A}

theorem shifted_read (a K t h : ℕ) (x : Path A) (j : Fin (t+2)) (i : Fin a) :
    (shift h)^[i.val] (shift (j.val*((K+1)*(a*h)):ℕ) x) =
      (shift h)^[ (targetSlot a K t j i).val ] x := by
  rw [shift_iterate,shift_iterate]
  funext k
  simp only [shift,targetSlot]
  push_cast
  congr 1
  ring

theorem spelled_targets (hℓ : 0 < ℓ) (S : Finset (Fin (slots a K t)))
    (hs : S ⊆ guardSlots a K t)
    (outside : ∀ i ∉ S,
      window (shift (rawLength ℓ n)) (chosen ℓ n) (slots a K t) x i =
        window (shift (rawLength ℓ n)) (chosen ℓ n) (slots a K t) y i)
    (visible :
      window (shift (rawLength ℓ n)) (surroundings ℓ n) (slots a K t) x =
        window (shift (rawLength ℓ n)) (surroundings ℓ n) (slots a K t) y)
    (j : Fin (t+2)) :
    block (j.val*((K+1)*(a*rawLength ℓ n))) (a*rawLength ℓ n) x =
      block (j.val*((K+1)*(a*rawLength ℓ n))) (a*rawLength ℓ n) y := by
  let start := j.val*((K+1)*(a*rawLength ℓ n))
  have eq (z : Path A) : block start (a*rawLength ℓ n) z =
      block 0 (a*rawLength ℓ n) (shift start z) := by
    funext i
    simp [block,shift,add_comm]
  change block start _ _ = block start _ _
  rw [eq,eq,window_iff hℓ n a]
  constructor
  · funext i
    simp only [start,window,shifted_read a K t]
    exact outside _ (fun hi => not_marked a K t j i (hs hi))
  · funext i
    simp only [start,window,shifted_read a K t]
    exact congrFun visible (targetSlot a K t j i)

end CutOverlaps.Slots
