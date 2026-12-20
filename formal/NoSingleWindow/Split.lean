import NoSingleWindow.Window

namespace NoSingleWindow

/-- A split across s, phrased with strict margins. Below s we test
only the prescribed fine scale. Above s even finer scales are allowed. -/
def Split (F : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (s : ℝ) : Prop :=
  (∃ a : ℝ, 0 < a ∧ ∃ l < s, ∃ t₀ : ℝ,
    ∀ t ≥ t₀, F t (a*w t) ≤ l * (a*w t)) ∧
  (∃ b : ℝ, 0 < b ∧ ∃ u > s, ∀ t₀ : ℝ,
    ∃ t ≥ t₀, ∃ v ≥ b*w t, u*v ≤ F t v)

theorem no_split {F : ℝ → ℝ → ℝ} {s : ℝ} {w : ℝ → ℝ} {N r T : ℕ → ℝ}
    (bounds : Estimates F s N r T) (width : Width w) :
    ¬ Split F w s := by
  rintro ⟨⟨a, ha, l, hl, t₀, low⟩, ⟨b, hb, u, hu, high⟩⟩
  rcases confinement bounds width with lower | upper
  · obtain ⟨t, ht, hp, hh⟩ := lower a ha ((s-l)/2) (by linarith) t₀
    exact (not_le_of_gt (mul_lt_mul_of_pos_right
      (show l < s-(s-l)/2 by linarith) (mul_pos ha (width.pos t hp))))
      (hh.trans (low t ht))
  · obtain ⟨T₀, hT⟩ := upper b hb ((u-s)/2) (by linarith)
    obtain ⟨t, ht, v, hv, h⟩ := high (max T₀ 1)
    obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht
    have vp : 0 < v := (mul_pos hb (width.pos t (by linarith))).trans_le hv
    exact (not_le_of_gt (mul_lt_mul_of_pos_right
      (show s+(u-s)/2 < u by linarith) vp)) (h.trans (hT t ht₁ v hv))

end NoSingleWindow
