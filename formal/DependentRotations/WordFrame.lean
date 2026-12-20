import DependentRotations.WordSplice

/-! Opposite monotonicity at all cuts of one word. In particular the
future comparison keeps the intervening noncommuting product in order. -/

noncomputable section
namespace DependentRotations.Mixing
open Mass

variable {α E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n i j : ℕ}

def frame (T : List α → E ≃ₗᵢ[ℝ] E) (i : ℕ) (w : Fin n → α) : E ≃ₗᵢ[ℝ] E :=
  T ((List.ofFn w).take i)

theorem frame_split {T : List α → E ≃ₗᵢ[ℝ] E} (hT : OutsideFirst T)
    (hij : i ≤ j) (w : Fin n → α) :
    frame T j w =
      (T (((List.ofFn w).drop i).take (j-i))).trans (frame T i w) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  unfold frame
  rw [List.take_add, Nat.add_sub_cancel_left, hT]

variable [Fintype α] (p : Mass (Fin n → α)) (T : List α → E ≃ₗᵢ[ℝ] E)

theorem read_prefix {x : Sample (Fin n → α) E}
    (hx : x ∈ p.past (frame T i) (splice i)) {w v : Fin n → α}
    (hw : (List.ofFn w).take i = (List.ofFn v).take i) :
    p.read (frame T i) x w = p.read (frame T i) x v := by
  have hs : splice i v w = w := by
    apply List.ofFn_injective
    rw [ofFn_splice, ← hw, List.take_append_drop]
  simpa only [hs] using hx v w

theorem read_suffix {x : Sample (Fin n → α) E}
    (hx : x ∈ p.future (frame T i) (splice i)) {w v : Fin n → α}
    (hw : (List.ofFn w).drop i = (List.ofFn v).drop i) :
    p.read (frame T i) x w = p.read (frame T i) x v := by
  have hs : splice i w v = w := by
    apply List.ofFn_injective
    rw [ofFn_splice, ← hw, List.take_append_drop]
  simpa only [hs] using hx w v

theorem past_increases (hij : i ≤ j) (hj : j ≤ n) :
    p.past (frame T i) (splice i) ≤ p.past (frame T j) (splice j) := by
  intro x hx w v
  have hi : (List.ofFn (splice j w v)).take i = (List.ofFn w).take i := by
    simpa only [List.take_take, min_eq_left hij] using congrArg (List.take i) (take_splice hj w v)
  have he := read_prefix p T hx hi
  unfold Mass.read frame at he ⊢
  rw [hi] at he
  rw [take_splice hj, (T ((List.ofFn w).take i)).symm.injective he]

theorem read_between (hT : OutsideFirst T) (hij : i ≤ j)
    (x : Sample (Fin n → α) E) (w : Fin n → α) :
    p.read (frame T i) x w =
      T (((List.ofFn w).drop i).take (j-i)) (p.read (frame T j) x w) := by
  rw [Mass.read, Mass.read, frame_split hT hij]
  exact ((T (((List.ofFn w).drop i).take (j-i))).apply_symm_apply _).symm

theorem future_decreases (hT : OutsideFirst T) (hij : i ≤ j) (hj : j ≤ n) :
    p.future (frame T j) (splice j) ≤ p.future (frame T i) (splice i) := by
  intro x hx w v
  have hi := drop_splice (hij.trans hj) w v
  have he : (List.ofFn (splice i w v)).drop j = (List.ofFn v).drop j := by
    simpa only [List.drop_drop, Nat.add_sub_of_le hij] using congrArg (List.drop (j-i)) hi
  rw [read_between p T hT hij, read_between p T hT hij x v, hi, read_suffix p T hx he]

end DependentRotations.Mixing
