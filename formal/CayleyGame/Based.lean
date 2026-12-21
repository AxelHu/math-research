import CayleyGame.Signs

/-!
# Restoring the omitted question

On a balanced projection, all off-diagonal mixed coefficients in
each row sum to zero. In particular, the modular test is unchanged
by omitting every pair containing one specified question.
-/

namespace CayleyGame

variable {X : Type*}

lemma mixed_one (f : X → ℤ) (w : List X) :
    mixed f (fun _ => 1) w - mixed (fun _ => 1) f w =
      (alternating (fun _ => 1) w - 1) * alternating f w := by
  induction w with
  | nil => simp [mixed, alternating]
  | cons x w ih =>
    simp only [mixed, alternating]
    linear_combination ih

variable [DecidableEq X]

lemma mixed_complement (t : X) (w : List X) (ht : alternating (delta t) w = 0) :
    mixed (delta t) (fun x => 1 - delta t x) w = 0 := by
  let g (x : X) : ℤ := 1 - delta t x
  have hd (x : X) : delta t x * g x = 0 := by
    by_cases h : x = t <;> simp [g, delta, h]
  have he : (fun _ : X => (1 : ℤ)) = fun x => delta t x + g x := by
    funext x
    simp [g]
  have hs := mixed_swap _ _ hd w
  have hm := mixed_one (delta t) w
  rw [ht, mul_zero, he, mixed_add_left, mixed_add_right] at hm
  rw [ht, zero_mul] at hs
  change mixed (delta t) g w = 0
  omega

variable [Fintype X]

lemma mixed_anchor {w : List X} {m : ℤ} {b t : X}
    (ht : alternating (delta t) w = 0) (hne : t ≠ b)
    (h : ∀ u, u ≠ b → t ≠ u → m ∣ mixed (delta t) (delta u) w) :
    m ∣ mixed (delta t) (delta b) w := by
  let f (u : X) := (1 - delta t u) * mixed (delta t) (delta u) w
  have hs : ∑ u, f u = 0 := by
    simpa only [f] using
      (expand_right _ (fun x => 1 - delta t x) w).symm.trans (mixed_complement t w ht)
  have hd : m ∣ ∑ u ∈ Finset.univ.erase b, f u := by
    apply Finset.dvd_sum
    intro u hu
    by_cases he : t = u
    · simp [f, delta, he]
    · exact (h u (Finset.mem_erase.mp hu).1 he).mul_left _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b)] at hs
  have hb := hd.neg_right
  rw [← eq_neg_of_add_eq_zero_right hs] at hb
  simpa [f, delta, Ne.symm hne] using hb

theorem restore_anchor {w : List X} {m : ℤ} (b : X)
    (h0 : ∀ t, alternating (delta t) w = 0)
    (h : ∀ t u, t ≠ b → u ≠ b → t ≠ u → m ∣ mixed (delta t) (delta u) w)
    (t u : X) (hne : t ≠ u) : m ∣ mixed (delta t) (delta u) w := by
  by_cases ht : t = b
  · subst t
    have hd := mixed_anchor (m := m) (h0 u) (Ne.symm hne) (fun x => h u x (Ne.symm hne))
    have he := mixed_swap _ _ (delta_disjoint hne) w
    rw [h0, zero_mul] at he
    rw [eq_neg_of_add_eq_zero_left he]
    exact hd.neg_right
  by_cases hu : u = b
  · subst u
    exact mixed_anchor (h0 t) ht (fun x => h t x ht)
  exact h _ _ ht hu hne

end CayleyGame
