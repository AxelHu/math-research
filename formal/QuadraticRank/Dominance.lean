import QuadraticRank.Profile

/-! Eliminate every input projection except the first one with
the same number of retained variables as the last budget. -/
namespace QuadraticRank.Profile

variable (P : Profile) {e c : ℤ}

theorem difference (e c : ℤ) :
    P.input e c - P.output e c =
      (P.k-c)*((P.r-P.j c)*P.loss c +
      (P.loss c-c)*(2*(P.j c+e)+(P.k-c)-1)) := by
  unfold input output loss kept H
  ring

theorem many_discarded (he : 0 ≤ e) (hc : c ∈ P.budgets) (hk : c < P.k)
    (hw : c ≤ P.loss c) : P.output e c < P.input e c := by
  obtain ⟨h,h'⟩ := P.mem_budgets.mp hc
  have hj := P.lower c h h'
  have hp := P.positive_loss hc
  have hv : 0 < P.r - P.j c := by
    unfold loss kept at hp
    omega
  have ht : 0 ≤ 2*(P.j c+e)+(P.k-c)-1 := by omega
  apply sub_pos.mp
  rw [P.difference]
  exact mul_pos (sub_pos.mpr hk) (add_pos_of_pos_of_nonneg
    (mul_pos hv hp) (mul_nonneg (sub_nonneg.mpr hw) ht))

theorem fewer_retained (he : 0 ≤ e) (hc : c ∈ P.budgets)
    (hlt : P.kept c < P.j P.k) (hw : P.loss c < c) :
    P.output e P.k < P.input e c := by
  obtain ⟨h,h'⟩ := P.mem_budgets.mp hc
  have hx := (P.kept_bounds hc).1
  have hd : 2*P.k ≤ H e (P.j P.k) - H e (P.kept c) := by
    calc
      _ ≤ 1 * (P.j P.k + P.kept c + 2*e + 1) := by omega
      _ ≤ (P.j P.k - P.kept c) * (P.j P.k + P.kept c + 2*e + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by have := P.hk; omega)
      _ = _ := by unfold H; ring
  have hu : (P.k-c)*P.loss c < P.k*P.k := by
    have hp := P.positive_loss hc
    have hk : 0 < P.k := by have := P.hk; omega
    calc
      _ ≤ P.k*P.loss c := mul_le_mul_of_nonneg_right (by omega) (by omega)
      _ < P.k*P.k := mul_lt_mul_of_pos_left (by omega) hk
  unfold output input
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ P.k by have := P.hk; omega),hu]

theorem off_block (he : 0 ≤ e) (hc : c ∈ P.budgets)
    (h : P.kept c ≠ P.j P.k) :
    P.output e c < P.input e c ∨ P.input e P.first < P.input e c := by
  by_cases hw : c ≤ P.loss c
  · have hne : c ≠ P.k := fun hck => h (hck ▸ P.kept_last)
    exact Or.inl (P.many_discarded he hc (lt_of_le_of_ne (P.mem_budgets.mp hc).2 hne) hw)
  exact Or.inr (lt_of_le_of_lt (P.first_vs_last e)
    (P.fewer_retained he hc (lt_of_le_of_ne (P.kept_bounds hc).2 h) (lt_of_not_ge hw)))

theorem eliminate_input (he : 0 ≤ e) (hc : c ∈ P.budgets)
    (hne : c ≠ P.first) :
    P.output e c < P.input e c ∨ P.input e P.first < P.input e c := by
  by_cases h : P.kept c = P.j P.k
  · exact Or.inr (P.final_dominance e hc h hne)
  exact P.off_block he hc h

/-- A projection that strictly beats every output option necessarily
retains the maximum number of variables and discards fewer than c. -/
theorem winning_projection (he : 0 ≤ e) (hc : c ∈ P.budgets)
    (best : ∀ d ∈ P.budgets, P.input e c ≤ P.input e d)
    (strict : ∀ d ∈ P.budgets, P.input e c < P.output e d) :
    c = P.first ∧ 1 ≤ P.r - P.j P.k ∧ P.r - P.j P.k < c ∧ c < P.k := by
  have eq : c = P.first := by
    by_contra ne
    rcases P.eliminate_input he hc ne with h | h
    · exact (strict c hc).not_ge h.le
    · exact (best _ P.first_spec.1).not_gt h
  have hk : c < P.k := by
    refine lt_of_le_of_ne (P.mem_budgets.mp hc).2 ?_
    intro h
    exact (strict c hc).ne (by rw [h, P.final_identity])
  have hw : P.loss c < c := lt_of_not_ge fun h =>
    (strict c hc).not_ge (P.many_discarded he hc hk h).le
  unfold loss at hw
  rw [eq,P.first_spec.2] at hw
  have := P.gap
  exact ⟨eq, by omega, by omega, hk⟩

end QuadraticRank.Profile
