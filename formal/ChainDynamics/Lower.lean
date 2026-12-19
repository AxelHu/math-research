import AnalyticSpectrum.Uncross.Dimension

/-! Finite height alone forces every real submodular function to be
bounded below. Neither a finite ground set nor measurability is needed. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

variable {X : Type*} [Lattice X] (D : Dimension X)

private theorem adjacent_bound {f : X → ℝ} {a b : X}
    (h : ¬ ∃ y : X, a < y ∧ y < b) :
    ∃ c : ℝ, ∀ x : X, a ≤ x → x ≤ b → c ≤ f x := by
  refine ⟨min (f a) (f b), ?_⟩
  intro x ha hb
  rcases ha.eq_or_lt with he | hl
  · rw [← he]
    exact min_le_left _ _
  rcases hb.eq_or_lt with he | hu
  · rw [he]
    exact min_le_right _ _
  exact (h ⟨x, hl, hu⟩).elim

theorem Dimension.interval_lower_bound {f : X → ℝ} (hf : Submodular f) (n : ℕ) :
    ∀ a b : X, D.dim b ≤ D.dim a + n →
      ∃ c : ℝ, ∀ x : X, a ≤ x → x ≤ b → c ≤ f x := by
  induction n with
  | zero =>
    intro a b hab
    apply adjacent_bound
    rintro ⟨y, hay, hyb⟩
    have := D.strict (hay.trans hyb)
    omega
  | succ n ih =>
    intro a b hab
    by_cases h : ∃ y : X, a < y ∧ y < b
    · obtain ⟨y, hay, hyb⟩ := h
      have ha := D.strict hay
      have hb := D.strict hyb
      obtain ⟨l, hl⟩ := ih a y (by omega)
      obtain ⟨r, hr⟩ := ih y b (by omega)
      refine ⟨l + r - f y, ?_⟩
      intro x hx hx'
      have hm := hl (x ⊓ y) (le_inf hx hay.le) inf_le_right
      have hj := hr (x ⊔ y) le_sup_right (sup_le hx' hyb.le)
      linarith [hf x y]
    · exact adjacent_bound h

variable [OrderTop X]

include D in
theorem Dimension.bottom_exists : ∃ a : X, ∀ x : X, a ≤ x := by
  classical
  have h : ∃ n : ℕ, ∃ a : X, D.dim a = n := ⟨_, ⊤, rfl⟩
  obtain ⟨a, ha⟩ := Nat.find_spec h
  refine ⟨a, fun x => ?_⟩
  by_contra hax
  have hlt : a ⊓ x < a :=
    lt_of_le_of_ne inf_le_left fun he => hax (inf_eq_left.mp he)
  have hmin : Nat.find h ≤ D.dim (a ⊓ x) := Nat.find_min' h ⟨_, rfl⟩
  exact (D.strict hlt).not_ge (ha.trans_le hmin)

include D in
theorem Dimension.submodular_lower_bound {f : X → ℝ} (hf : Submodular f) :
    ∃ c : ℝ, ∀ x : X, c ≤ f x := by
  obtain ⟨a, ha⟩ := D.bottom_exists
  obtain ⟨c, hc⟩ := D.interval_lower_bound hf (D.dim ⊤) a ⊤ (by omega)
  exact ⟨c, fun x => hc x (ha x) le_top⟩

end AnalyticSpectrum.Uncross
