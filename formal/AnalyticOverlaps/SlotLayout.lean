import AnalyticOverlaps.SlotProducts
import Mathlib.Logic.Equiv.Fin.Basic

/-! Flatten independent guards into a single word, and locate every
letter of an alternating target and guard row. The final target has
no guard after it. -/

noncomputable section
namespace AnalyticOverlaps.Slot
open Finset

variable {Λ A C X Y : Type*} {n K k : ℕ}

lemma push_equiv [Fintype X] (e : X ≃ Y) (w : X → ℝ) (p : Y → ℝ)
    (he : ∀ x, w x = p (e x)) : push e w = p := by
  funext y
  unfold push
  rw [sum_eq_single (e.symm y)]
  · simp [he]
  · intro x _ hx
    exact if_neg (fun h => hx (e.eq_symm_apply.mpr h))
  · simp

/-- Ordered blocks of equal length cut out of one string of letters. -/
def blocks (Λ : Type*) (a b : ℕ) : Row Λ (a*b) ≃ Row (Row Λ b) a where
  toFun v i j := v (finProdFinEquiv (i,j))
  invFun r x := r (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2
  left_inv := by
    intro v
    funext x
    exact congrArg v (finProdFinEquiv.apply_symm_apply x)
  right_inv := by intro r; funext i j; simp

theorem blocks_law [Fintype Λ] (p : Λ → ℝ) (a b : ℕ) :
    push (blocks Λ a b) (wordLaw p (a*b)) = wordLaw (wordLaw p b) a := by
  apply push_equiv
  intro v
  rw [wordLaw, ← Equiv.prod_comp finProdFinEquiv (fun i => p (v i)), Fintype.prod_prod_type]
  rfl

theorem blocks_prob [Fintype Λ] (p : Λ → ℝ) (a b : ℕ) (E : Row (Row Λ b) a → Prop) :
    prob (wordLaw p (a*b)) (E ∘ blocks Λ a b) = prob (wordLaw (wordLaw p b) a) E := by
  rw [← blocks_law, prob, prob, push_mean _ _ (fun g => hit (E g))]
  rfl

/-- It suffices to have the one-pair probability estimate on a single
string of guard letters. The actual comparison reuses their prefixes. -/
theorem localBound_of_letters [Fintype Λ] {p : Λ → ℝ} {c : A → C}
    {T : LocalTest A (Row Λ (K*n))} {cost : ℕ → ℝ}
    (hf : ∀ (L : ℕ), 2 ≤ L → L ≤ k → ∀ u v : Row A L, (∀ j, c (v j) = c (u j)) →
      prob (wordLaw p ((L-1)*(K*n))) (LocalFirst T L u v ∘ blocks Λ (L-1) (K*n)) ≤ cost L) :
    LocalBound T (wordLaw p (K*n)) c cost k := by
  intro L hL hfit u v hc
  rw [← blocks_prob]
  exact hf L hL hfit u v hc

/-- The number of letters in k targets and k-1 guards. -/
def lengthRow (n K k : ℕ) := k*n + (k-1)*(K*n)

abbrev Location (n K k : ℕ) :=
  (Fin k × Fin n) ⊕ (Fin (k-1) × Fin (K*n))

def position : Location n K k → ℕ
  | .inl (i,j) => i.val * (n + K*n) + j.val
  | .inr (i,j) => i.val * (n + K*n) + (n + j.val)

lemma lengthRow_pos {k : ℕ} (hk : 0 < k) (n K : ℕ) :
    lengthRow n K k = (k-1)*(n + K*n) + n := by
  cases k with
  | zero => omega
  | succ k => simp only [lengthRow, Nat.succ_sub_one, Nat.succ_mul, Nat.mul_add]; omega

lemma position_lt (x : Location n K k) : position x < lengthRow n K k := by
  rcases x with ⟨i,j⟩ | ⟨i,j⟩
  · have h := Nat.mul_le_mul_right (n + K*n) (show i.val ≤ k-1 by omega)
    have hi := i.isLt
    rw [lengthRow_pos (k := k) (by omega)]
    simp only [position]
    omega
  · have h := Nat.mul_le_mul_right (n + K*n) i.isLt
    rw [Nat.succ_mul] at h
    have hi := i.isLt
    rw [lengthRow_pos (k := k) (by omega)]
    simp only [position]
    omega

lemma position_parts {i j a b m : ℕ} (ha : a < m) (hb : b < m)
    (he : i*m+a = j*m+b) : i = j ∧ a = b := by
  have h (s t : ℕ) (hst : s < t) : s*m+m ≤ t*m := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right m hst
  rcases Nat.lt_trichotomy i j with hi|hi|hi
  · have := h i j hi
    omega
  · subst j
    omega
  · have := h j i hi
    omega

lemma position_injective : Function.Injective (position (n := n) (K := K) (k := k)) := by
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨s,t⟩|⟨s,t⟩) h <;> simp only [position] at h
  · obtain ⟨hi, hj⟩ := position_parts (by omega) (by omega) h
    rw [Fin.ext hi, Fin.ext hj]
  · have := position_parts (by omega) (by omega) h
    omega
  · have := position_parts (by omega) (by omega) h
    omega
  · obtain ⟨hi, hj⟩ := position_parts (by omega) (by omega) h
    rw [Fin.ext hi, Fin.ext (Nat.add_left_cancel hj)]

/-- Bijection onto all letters in the alternating row, including k=1. -/
def layout (n K k : ℕ) : Location n K k ≃ Fin (lengthRow n K k) :=
  Equiv.ofBijective (fun x => ⟨position x, position_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => position_injective (congrArg Fin.val h), by
        rw [Fintype.card_fin]
        simp [Location, lengthRow]⟩)

end AnalyticOverlaps.Slot
