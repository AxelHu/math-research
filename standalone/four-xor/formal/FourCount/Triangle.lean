module

public import FourCount.Encode

@[expose] public section

open Module

namespace FourCount

noncomputable section

variable {n : ℕ}

abbrev Admissible (H : Mat n) := {C : Mat n // C.transpose * H + H * C = H}

lemma mat_card (n : ℕ) : Nat.card (Mat n) = 2 ^ (n * n) := by
  rw [card_space, finrank_matrix, Fintype.card_fin, finrank_self, mul_one]

lemma lower_ext {H : Mat n} (hH : IsUnit H) (hs : H.transpose = H)
    {C D : Admissible H}
    (hl : ∀ i j, j ≤ i → (H * C.val) i j = (H * D.val) i j) : C = D := by
  apply Subtype.ext
  apply hH.mul_left_cancel
  have he (X : Admissible H) : (H * X.val).transpose + H * X.val = H := by
    rw [Matrix.transpose_mul, hs]
    exact X.property
  ext i j
  rcases le_total j i with hij | hij
  · exact hl _ _ hij
  · have ha := congrArg (fun M : Mat n => M i j) ((he C).trans (he D).symm)
    simp only [Matrix.add_apply, Matrix.transpose_apply] at ha
    rw [hl j i hij] at ha
    exact add_left_cancel ha

def pack (H : Mat n) (p : Admissible H × Admissible H) : Mat n × Space n :=
  (Matrix.of fun i j => if j ≤ i then (H * p.1.val) i j else (H * p.2.val) j i,
    fun i => (H * p.2.val) i i)

lemma pack_injective {H : Mat n} (hH : IsUnit H) (hs : H.transpose = H) :
    Function.Injective (pack H) := by
  intro p q h
  have h1 i j := congrArg (fun z : Mat n × Space n => z.1 i j) h
  have h2 i := congrArg (fun z : Mat n × Space n => z.2 i) h
  apply Prod.ext
  · apply lower_ext hH hs
    intro i j hj
    simpa only [pack, Matrix.of_apply, ite_eq_left hj] using h1 i j
  · apply lower_ext hH hs
    intro i j hj
    rcases hj.eq_or_lt with rfl | hlt
    · exact h2 _
    simpa only [pack, Matrix.of_apply, ite_eq_right (not_le.mpr hlt)] using h1 j i

lemma admissible_size {t : ℕ} (H : Mat (32 * t)) (hH : IsUnit H)
    (hs : H.transpose = H) :
    Nat.card (Admissible H) ≤ 2 ^ (512 * t * t + 16 * t) := by
  have h := Nat.card_le_card_of_injective _ (pack_injective hH hs)
  rw [Nat.card_prod, Nat.card_prod, mat_card, card_space (Space _), dim_space, ← pow_add,
    show 32 * t * (32 * t) + 32 * t = (512 * t * t + 16 * t) + (512 * t * t + 16 * t)
      by ring, pow_add] at h
  by_contra! hn
  exact (not_lt.mpr h) (Nat.mul_self_lt_mul_self hn)

end

end FourCount
