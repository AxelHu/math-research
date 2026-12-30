module

public import FourCount.Triangle

@[expose] public section

open Module

namespace FourCount

noncomputable section

variable {n : ℕ}

abbrev Witness (H : Mat n) (d : ℕ) :=
  Σ C : Admissible H, Near C.val d × Near C.val d × Near C.val d

abbrev Triple (n : ℕ) := Mat n × Mat n × Mat n

def forget (H : Mat n) (d : ℕ) (p : Witness H d) : Triple n :=
  (p.2.1.val, p.2.2.1.val, p.2.2.2.val)

lemma witness_bound {t : ℕ} (H : Mat (32 * t)) (hH : IsUnit H)
    (hs : H.transpose = H) :
    Nat.card (Witness H t) ≤ 2 ^ (3008 * t * t + 16 * t) := by
  classical
  let e := 2 ^ (832 * t * t)
  have he (C : Admissible H) : Nat.card (Near C.val t) ≤ e := near_size H C.val hH C.property
  unfold Witness
  rw [Nat.card_sigma]
  calc
    _ ≤ ∑ _ : Admissible H, e * (e * e) := by
      apply Finset.sum_le_sum
      intro C _
      rw [Nat.card_prod, Nat.card_prod]
      exact Nat.mul_le_mul (he C) (Nat.mul_le_mul (he C) (he C))
    _ = Nat.card (Admissible H) * (e * (e * e)) := by
      rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ 2 ^ (512 * t * t + 16 * t) * (e * (e * e)) :=
      Nat.mul_le_mul_right _ (admissible_size H hH hs)
    _ = _ := by
      unfold e
      rw [← pow_add, ← pow_add, ← pow_add]
      congr 1
      ring

lemma triple_card (t : ℕ) : Nat.card (Triple (32 * t)) = 2 ^ (3072 * t * t) := by
  unfold Triple
  rw [Nat.card_prod, Nat.card_prod, mat_card, ← pow_add, ← pow_add]
  congr 1
  ring

/-- A single triple resists every admissible endomorphism. -/
theorem exists_triple (hn : 32 ≤ n) (hdiv : 32 ∣ n)
    (H : Mat n) (hH : IsUnit H) (hs : H.transpose = H) :
    ∃ U V W : Mat n, ∀ C : Mat n, C.transpose * H + H * C = H →
      ¬ ((C * U - U * C).rank ≤ n / 32 ∧ (C * V - V * C).rank ≤ n / 32 ∧
        (C * W - W * C).rank ≤ n / 32) := by
  obtain ⟨t,rfl⟩ := hdiv
  have ht : 1 ≤ t := by omega
  have hp : 3008 * t * t + 16 * t < 3072 * t * t := by nlinarith
  have hlt : Nat.card (Witness H t) < Nat.card (Triple (32 * t)) := by
    rw [triple_card]
    exact lt_of_le_of_lt (witness_bound H hH hs) (Nat.pow_lt_pow_right (by decide) hp)
  have hf : ¬ Function.Surjective (forget H t) := by
    intro hs'
    exact hlt.not_ge (Nat.card_le_card_of_surjective _ hs')
  unfold Function.Surjective at hf
  push Not at hf
  obtain ⟨⟨U,V,W⟩,hnone⟩ := hf
  refine ⟨U,V,W,?_⟩
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 32)]
  intro C hc he
  exact hnone ⟨⟨C,hc⟩,⟨U,he.1⟩,⟨V,he.2.1⟩,⟨W,he.2.2⟩⟩ rfl

end

end FourCount
