import CayleyGame.Pairs

/-!
# A short construction for even multiples

Insert one copy of a base row before a reversed word and one after
it. Their signs cancel. The original signed counts are doubled, but
on each player projection of signed count zero the two mixed matrices
add to zero off the diagonal.
-/

namespace CayleyGame

variable {X : Type*}

lemma alternating_append (f : X → ℤ) (w v : List X) :
    alternating f (w ++ v) = alternating f w + (-1 : ℤ) ^ w.length * alternating f v := by
  induction w with
  | nil => simp [alternating]
  | cons x w ih =>
    rw [List.cons_append, alternating, alternating, ih, List.length_cons, pow_succ]
    ring

lemma mixed_append (f g : X → ℤ) (w v : List X) :
    mixed f g (w ++ v) = mixed f g w + mixed f g v +
      (-1 : ℤ) ^ w.length * alternating f w * alternating g v := by
  induction w with
  | nil => simp [mixed, alternating]
  | cons x w ih =>
    rw [List.cons_append, mixed, mixed, alternating_append, alternating, ih,
      List.length_cons, pow_succ]
    ring

lemma alternating_reverse (f : X → ℤ) (w : List X) :
    alternating f w.reverse = -((-1 : ℤ) ^ w.length) * alternating f w := by
  induction w with
  | nil => simp [alternating]
  | cons x w ih =>
    rw [List.reverse_cons, alternating_append, ih, List.length_reverse,
      List.length_cons, pow_succ]
    simp only [alternating]
    ring

lemma mixed_reverse (f g : X → ℤ) (w : List X) :
    mixed f g w.reverse = mixed g f w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons, mixed_append, ih, alternating_reverse, List.length_reverse]
    simp only [mixed, alternating]
    have h : ((-1 : ℤ) ^ w.length) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    linear_combination -(alternating f w * g x) * h

def foldWord (w : List X) (b : X) := w ++ b :: (w.reverse ++ [b])

lemma fold_even (w : List X) (b : X) : Even (foldWord w b).length := by
  refine ⟨w.length + 1, ?_⟩
  simp [foldWord]
  omega

lemma alternating_fold (f : X → ℤ) {w : List X} (hw : Even w.length) (b : X) :
    alternating f (foldWord w b) = 2 * alternating f w := by
  simp only [foldWord, alternating_append, alternating_reverse, List.length_reverse,
    alternating, hw.neg_one_pow]
  ring

lemma mixed_fold (f g : X → ℤ) (h : ∀ x, f x * g x = 0) {w : List X}
    (hf : alternating f w = 0) (hg : alternating g w = 0) (b : X) :
    mixed f g (foldWord w b) = 0 := by
  simp only [foldWord, mixed_append, mixed_reverse, alternating_append, alternating_reverse,
    List.length_reverse, mixed, alternating, hf, hg]
  have he := mixed_swap f g h w
  rw [hf, hg] at he
  linear_combination he - ((-1 : ℤ) ^ w.length) * h b

end CayleyGame
