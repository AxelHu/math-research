import QuadraticRank.Dominance

/-! A unit increment in the budget profile forces a strict descent
to a neighbouring output cost. No smoothness assumption on the other
increments is used. -/
namespace QuadraticRank.Profile

variable (P : Profile) {e d : ℤ}

/-- It suffices to test budget one and jumps of more than one
variable. The final output cost is already an input cost. -/
def jump (d : ℤ) : Prop := d = 1 ∨ P.j (d-1) + 1 < P.j d

theorem H_increasing {x y : ℤ} (he : 0 ≤ e) (hx : 0 ≤ x) (hy : x ≤ y) :
    H e x ≤ H e y := by
  apply sub_nonneg.mp
  have h : H e y - H e x = (y-x)*(y+x+2*e+1) := by unfold H; ring
  rw [h]
  exact mul_nonneg (by omega) (by omega)

theorem negative_second_difference (he : 0 ≤ e) (h1 : 1 < d) (hk : d < P.k)
    (unit : P.j d = P.j (d-1) + 1) :
    P.output e (d-1) + P.output e (d+1) < 2*P.output e d := by
  have hj := P.lower d (by omega) hk.le
  have hg : P.j d + 1 ≤ P.j (d+1) := by
    simpa using P.grow d (d+1) (by omega) (by omega) (by omega)
  have hH := H_increasing he (show 0 ≤ P.j d + 1 by omega) hg
  have hprev : P.j (d-1) = P.j d - 1 := by omega
  unfold output
  rw [hprev]
  have hplus := mul_le_mul_of_nonneg_left hH (show 0 ≤ d+1 by omega)
  unfold H at hplus ⊢
  linarith only [hplus,h1,hj,he]

theorem output_descent (he : 0 ≤ e) (hd : d ∈ P.budgets) (hk : d < P.k)
    (h : ¬P.jump d) :
    ∃ i ∈ P.budgets, P.output e i < P.output e d := by
  obtain ⟨hd',_⟩ := P.mem_budgets.mp hd
  unfold jump at h
  have h1 : 1 < d := by omega
  have hstep := P.grow (d-1) d (by omega) (by omega) hk.le
  have hdiff := P.negative_second_difference he h1 hk (by omega)
  by_cases hl : P.output e (d-1) < P.output e d
  · exact ⟨d-1, P.mem_budgets.mpr ⟨by omega, by omega⟩, hl⟩
  exact ⟨d+1, P.mem_budgets.mpr ⟨by omega,by omega⟩, by omega⟩

/-- An output minimizer must occur at a profile jump, the first budget
or the last one. This also rules out a tied minimum at an interior
unit step. -/
theorem output_minimizer (he : 0 ≤ e) (hd : d ∈ P.budgets)
    (hm : ∀ i ∈ P.budgets, P.output e d ≤ P.output e i) :
    P.jump d ∨ d = P.k := by
  by_cases h : P.jump d
  · exact Or.inl h
  right
  by_contra hne
  obtain ⟨i,hi,lt⟩ := P.output_descent he hd
    (lt_of_le_of_ne (P.mem_budgets.mp hd).2 hne) h
  exact (hm i hi).not_gt lt

end QuadraticRank.Profile
