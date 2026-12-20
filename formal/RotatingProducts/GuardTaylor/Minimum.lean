import RotatingProducts.GuardTaylor.Determinant
import RotatingProducts.GuardTaylor.States

/-! A single polynomial certificate on the first differing block
bounds the minimum total degree across the entire list of blocks. -/

noncomputable section

namespace GuardTaylor

open MvPowerSeries Matrix

variable {σ K β ι : Type*} [Field K] [Fintype β]
  [Fintype ι] [DecidableEq ι] {N H i₀ : ℕ}
  {A : ℕ → Matrix β β (MvPowerSeries σ K)}
  {Δ : ℕ → β → MvPowerSeries σ K} {ξ : σ → K}

/-- The same coefficient is chosen throughout. Only that coefficient
has to vanish before j among coefficients of its own degree. -/
structure Selected (Δ : ℕ → β → MvPowerSeries σ K) (N i₀ bound : ℕ)
    (d : σ →₀ ℕ) (j : ℕ) : Prop where
  degree : Finsupp.degree d ≤ bound
  above : i₀ ≤ j
  index : j < N
  witness : extract d Δ j ≠ 0
  first : ∀ i, i < j → extract d Δ i = 0
  lower : ∀ i, i < N → ∀ r, Below (Finsupp.degree d) (Δ i r)

omit [Fintype β] in
theorem extract_eq_zero {d : σ →₀ ℕ} {i : ℕ} (h : Δ i = 0) :
    extract d Δ i = 0 := by
  funext r
  simp [extract, h]

omit [Fintype β] in
theorem witness_of_coeff {d : σ →₀ ℕ} {i : ℕ} {r : β} (h : coeff d (Δ i r) ≠ 0) :
    extract d Δ i ≠ 0 := by
  intro hz
  exact h (congrFun hz r)

/-- After the first actual difference, a later index j can be needed
to see the first nonzero coefficient of the *least* total degree. -/
theorem least_coefficient (hi : i₀ < N) (hfirst : ∀ i, i < i₀ → Δ i = 0)
    (r₀ : β) (cert : Certificate ι ξ H ((A i₀ *ᵥ Δ i₀) r₀)) :
    ∃ d j, Selected Δ N i₀ (Fintype.card ι * H) d j := by
  classical
  let P (s : ℕ) := ∃ d : σ →₀ ℕ, Finsupp.degree d = s ∧
    ∃ i, i < N ∧ extract d Δ i ≠ 0
  have hb (s : ℕ) (h : ∀ i, i < N → ∀ r, Below s (Δ i r)) :
      s ≤ Fintype.card ι * H := by
    apply cert.order_bound
    rw [← first_state A Δ i₀ hfirst]
    exact state_below h _ hi r₀
  have he : ∃ s, P s := by
    by_contra hempty
    have h := hb (Fintype.card ι * H + 1) (by
      intro i hi' r d _
      by_contra hn
      exact hempty ⟨_, d, rfl, i, hi', witness_of_coeff hn⟩)
    exact (Nat.lt_succ_self _).not_ge h
  obtain ⟨d, hd, hw⟩ := Nat.find_spec he
  have below : ∀ i, i < N → ∀ r, Below (Finsupp.degree d) (Δ i r) := by
    intro i hi' r u hu
    by_contra hn
    exact Nat.find_min he (hu.trans_eq hd) ⟨u, rfl, i, hi', witness_of_coeff hn⟩
  let j := Nat.find hw
  obtain ⟨hj, hn⟩ := Nat.find_spec hw
  refine ⟨d, j, hb _ below, ?_, hj, hn, ?_, below⟩
  · exact le_of_not_gt fun h => hn (extract_eq_zero (hfirst _ h))
  · intro i hij
    by_contra h
    exact Nat.find_min hw hij ⟨hij.trans hj, h⟩

/-- All coefficients below the selected degree vanish in every state.
At the selected degree the specialization uses just the constant
matrices. A nonzero first step and a zero terminal state are preserved. -/
theorem selected_recurrence [DecidableEq β]
    {bound : ℕ} {d : σ →₀ ℕ} {j : ℕ} (sel : Selected Δ N i₀ bound d j)
    (hinv : ∀ i, i < N → ∃ B, B * A i = 1) (hend : state A Δ N = 0) :
    (∀ i, i ≤ N → ∀ r, Below (Finsupp.degree d) (state A Δ i r)) ∧
    (∀ i, i ≤ N → extract d (state A Δ) i = state (center A) (extract d Δ) i) ∧
    state (center A) (extract d Δ) (j+1) = center A j *ᵥ extract d Δ j ∧
    state (center A) (extract d Δ) (j+1) ≠ 0 ∧
    state (center A) (extract d Δ) N = 0 := by
  have he := state_leading (A := A) sel.lower (d := d) rfl
  refine ⟨state_below sel.lower, he, first_state _ _ _ sel.first,
    first_state_ne _ _ _ sel.first sel.witness (center_invertible (hinv _ sel.index)), ?_⟩
  rw [← he N le_rfl]
  exact extract_eq_zero hend

end GuardTaylor
