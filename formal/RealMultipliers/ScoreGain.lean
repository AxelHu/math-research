import RealMultipliers.Guarded

/-! Lower bounds uniform in the incoming points compose by addition.
We apply them to a complete enumeration of the masks and to repetitions. -/
noncomputable section
namespace RealMultipliers.Example
open Letter Keys Rows Blocks Finset
variable {r b c a d : ℝ} {u v p q : List Letter} {S : Finset ℕ} {ℓ : ℕ}

def Gain (r b c : ℝ) (u v : List Letter) (a : ℝ) : Prop :=
  ∀ x ∈ disk, x ∈ segment → ∀ y ∈ disk, y ∈ segment →
    a ≤ score (maps r b c) x u - score (maps r b c) y v

theorem Gain.mono (h : Gain r b c u v a) (hd : d ≤ a) : Gain r b c u v d :=
  fun x hx ex y hy ey => hd.trans (h x hx ex y hy ey)

theorem Gain.empty (r b c : ℝ) : Gain r b c [] [] 0 := by
  intro x _ _ y _ _
  simp [score, word]

theorem Gain.constant (r b c : ℝ) (k : ℕ) :
    Gain r b c (List.replicate k R) (List.replicate k R) 0 := by
  rintro _ _ ⟨x, _, rfl⟩ _ _ ⟨y, _, rfl⟩
  rw [score, score, (action_repeat r b c x k).derivative.deriv,
    (action_repeat r b c y k).derivative.deriv, sub_self]

theorem Parameters.score_add (A : Parameters r b c) (u v : List Letter) {z : ℂ}
    (hz : z ∈ disk) : score (maps r b c) z (u++v) =
    score (maps r b c) (word (maps r b c) v z) u + score (maps r b c) z v := by
  unfold score
  rw [A.family.append_deriv _ _ hz, norm_mul, Real.log_mul
    (norm_ne_zero_iff.mpr (A.family.word_regular u (A.family.maps v hz)))
    (norm_ne_zero_iff.mpr (A.family.word_regular v hz))]

theorem Gain.append (h : Gain r b c u v a) (A : Parameters r b c)
    (g : Gain r b c p q d) : Gain r b c (u++p) (v++q) (a+d) := by
  intro x hx ex y hy ey
  rw [A.score_add _ _ hx, A.score_add _ _ hy]
  linarith [h _ (A.family.maps p hx) (A.segment_word p ex)
    _ (A.family.maps q hy) (A.segment_word q ey), g x hx ex y hy ey]

theorem Gain.repeated (h : Gain r b c u v a) (A : Parameters r b c) (n : ℕ) :
    Gain r b c (copies u n) (copies v n) (n*a) := by
  induction n with
  | zero => simpa [copies] using empty r b c
  | succ n ih =>
    rw [copies, copies, Nat.cast_succ, add_mul, one_mul, add_comm]
    exact h.append A ih

theorem Gain.at_fixed (h : Gain r b c u v a) (A : Parameters r b c)
    (hu : u ≠ []) (hv : v ≠ []) {x y : ℂ} (hx : x ∈ disk) (hy : y ∈ disk)
    (fx : word (maps r b c) u x = x) (fy : word (maps r b c) v y = y) :
    Real.exp a ≤ ‖deriv (word (maps r b c) u) x / deriv (word (maps r b c) v) y‖ := by
  have he := h x hx (A.segment_fixed hu hx fx) y hy (A.segment_fixed hv hy fy)
  rw [norm_div, ← Real.le_log_iff_exp_le
    (div_pos (norm_pos_iff.mpr (A.family.word_regular u hx))
      (norm_pos_iff.mpr (A.family.word_regular v hy))),
    Real.log_div (norm_ne_zero_iff.mpr (A.family.word_regular u hx))
      (norm_ne_zero_iff.mpr (A.family.word_regular v hy))]
  exact he

namespace Parameters
variable (A : Parameters r b c)
include A

theorem list_gain (hS : ∀ i : S, i.val < ℓ) (l : List (Key S)) :
    Gain r b c
      (row (front ℓ R F G false) (List.replicate (ℓ+3) R) l)
      (row (front ℓ R F G true) (List.replicate (ℓ+3) R) l)
      ((l.map (leading r b c ℓ S)).sum - l.length * (4*r^(2*ℓ+5))) := by
  induction l with
  | nil => simpa using Gain.empty r b c
  | cons x l ih =>
    have he : Gain r b c (slot ℓ false x) (slot ℓ true x)
        (leading r b c ℓ S x - 4*r^(2*ℓ+5)) := by
      intro p _ hp q _ hq
      linarith [(abs_le.mp (A.slot_pair hS x hp hq)).1]
    rw [row_cons, row_cons, ← List.append_assoc, ← List.append_assoc,
      List.length_cons, List.map_cons, List.sum_cons, Nat.cast_succ]
    apply (he.append A ih).mono
    exact le_of_eq (by ring)

theorem padded_gain (hS : ∀ i : S, i.val < ℓ) :
    Gain r b c (padded R F G ℓ S false) (padded R F G ℓ S true)
      ((2 * (2:ℝ)^S.card) *
        (S.card * (b^2*(1-r)*c^2/16) * r^(ℓ+2) - 4*r^(2*ℓ+5))) := by
  have he := A.list_gain hS univ.toList
  rw [← List.sum_toFinset _ (nodup_toList _), toList_toFinset, keys_size,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at he
  have hg := Gain.constant r b c (ℓ+3)
  apply ((hg.append A he).append A hg).mono
  linarith [leading_lower A.pos A.small A.first A.left.le A.second A.right.le hS]

end Parameters
end RealMultipliers.Example
