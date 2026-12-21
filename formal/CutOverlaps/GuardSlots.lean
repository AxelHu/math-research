import CutOverlaps.Simultaneous
import CutOverlaps.Positions

/-! A return with t+2 targets of a slots each has t+1 guards of
K*a slots. Mark every guard slot. The chosen coordinate lies in
the interior of its slot, including in the first slot of a guard. -/

noncomputable section
namespace CutOverlaps

def slots (a K t : ℕ) := (t+1)*((K+1)*a)+a

theorem slots_length (a h K t : ℕ) :
    slots a K t * h = spanLength (a*h) ((K+1)*(a*h)) (t+2) := by
  rw [spanLength,show t+2-1 = t+1 by omega,slots]
  ring

def guardSlot (a K t : ℕ) (z : Fin (t+1) × Fin (K*a)) : Fin (slots a K t) :=
  ⟨z.1.val*((K+1)*a)+a+z.2.val,by
    have h := Nat.mul_le_mul_right ((K+1)*a) z.1.isLt
    rw [Nat.succ_mul] at h
    have e : (K+1)*a = K*a+a := by ring
    unfold slots
    omega⟩

theorem guardSlot_injective (a K t : ℕ) : Function.Injective (guardSlot a K t) := by
  intro x y h
  have e := congrArg Fin.val h
  simp only [guardSlot] at e
  have b : (K+1)*a = K*a+a := by ring
  have i : x.1.val = y.1.val := by
    rcases lt_trichotomy x.1.val y.1.val with u|u|u
    · have z := Nat.mul_le_mul_right ((K+1)*a) u
      rw [Nat.succ_mul] at z
      omega
    · exact u
    · have z := Nat.mul_le_mul_right ((K+1)*a) u
      rw [Nat.succ_mul] at z
      omega
  rw [i] at e
  exact Prod.ext (Fin.ext i) (Fin.ext (by omega))

def guardSlots (a K t : ℕ) := Finset.univ.image (guardSlot a K t)

theorem guardSlots_card (a K t : ℕ) :
    (guardSlots a K t).card = (t+1)*(K*a) := by
  rw [guardSlots,Finset.card_image_of_injective _ (guardSlot_injective _ _ _)]
  simp

theorem guardSlots_many (a t : ℕ) {K : ℕ} (hk : 8 ≤ K) :
    3 * slots a K t ≤ 4 * (guardSlots a K t).card := by
  rw [guardSlots_card,slots]
  have d : 3 * ((t+1)*((K+1)*a)+a) = (3*((t+1)*(K+1)+1))*a := by ring
  rw [d,←mul_assoc,←mul_assoc]
  apply Nat.mul_le_mul_right
  nlinarith

theorem interior_after_skip (a h K t : ℕ) (z : Fin (t+1) × Fin (K*a))
    {start skip len : ℕ} (lo : skip ≤ start) (hi : start + len ≤ h) :
    (z.1.val*((K+1)*a)+a)*h + skip ≤ (guardSlot a K t z).val*h + start ∧
      (guardSlot a K t z).val*h + start + len ≤ (z.1.val+1)*((K+1)*a)*h := by
  let b := z.1.val*((K+1)*a)+a
  have u : b ≤ (guardSlot a K t z).val := Nat.le_add_right _ _
  have v : (guardSlot a K t z).val + 1 ≤ (z.1.val+1)*((K+1)*a) := by
    rw [Nat.succ_mul,show (K+1)*a = K*a+a by ring]
    simp only [guardSlot,Nat.succ_mul]
    omega
  exact ⟨Nat.add_le_add (Nat.mul_le_mul_right h u) lo,by
    have e := Nat.mul_le_mul_right h v
    rw [Nat.succ_mul] at e
    omega⟩

end CutOverlaps
