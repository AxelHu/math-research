import RareLevels.Ledger

/-! The total expected gain at one first height, in terms of its
three nonnegative masses after multiplication by that height. -/

noncomputable section
namespace RareLevels.Two

def levelGain (p q α γ s t f g m : ℝ) :=
  gain (1/q) (rate p α s) f + gain (1/q) (rate p γ t) g +
  gain (1/q) (rate p α s + rate p γ t) m

variable {p q A s t α γ f g m : ℝ}

theorem level_charge (hpq : p.HolderConjugate q) (ha : 0 < A)
    (hs : 0 < s) (ht : 0 < t) (hα : 0 < α) (hγ : 0 < γ)
    (hf : 0 ≤ f) (hg : 0 ≤ g) (hm : 0 ≤ m) :
    let z := rate p α s + rate p γ t
    levelGain p q α γ s t f g m ≤
      unit p q A * ((1-1/q)*(α+γ)) +
      (linear p q A α (rate p α s/z) s f m + linear p q A γ (rate p γ t/z) t g m) := by
  let z := rate p α s + rate p γ t
  have hl := rate_pos p hα hs
  have hr := rate_pos p hγ ht
  have hz : 0 < z := add_pos hl hr
  have hu := one_div_pos.mpr hpq.symm.pos
  have hu' : 1/q < 1 := (div_lt_one hpq.symm.pos).mpr hpq.symm.lt
  have hk := unit_pos hpq ha
  have h₁ := ledger hpq ha hs hα hf hm hz
  have h₂ := ledger hpq ha ht hγ hg hm hz
  have h₃ := paired_margin hu hu' hl hr hα.le hγ.le (div_nonneg hm hk.le)
    (scaled_nonneg hpq ha hs hf) (scaled_nonneg hpq ha hs (add_nonneg hf hm))
    (scaled_nonneg hpq ha ht hg) (scaled_nonneg hpq ha ht (add_nonneg hg hm))
    (same_mass hpq ha hs α f m) (same_mass hpq ha ht γ g m)
  have h₄ : gain (1/q) z (m*(rate p α s/z)) + gain (1/q) z (m*(rate p γ t/z)) =
      gain (1/q) z m := by
    have he : m*(rate p α s/z)+m*(rate p γ t/z) = m := by
      rw [← mul_add,← add_div,div_self hz.ne',mul_one]
    unfold gain
    rw [← add_mul,he]
  have h₅ := mul_le_mul_of_nonneg_left h₃ hk.le
  unfold levelGain
  dsimp only
  unfold z at h₁ h₂ h₄
  linarith only [h₁,h₂,h₄,h₅]

end RareLevels.Two
