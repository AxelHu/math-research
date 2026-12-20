import RotatingProducts.GuardTaylor.Minimum

/-! The same minimal degree, multi-index, and first position survive
every embedding of the coefficient field. -/

noncomputable section

namespace GuardTaylor

open MvPowerSeries Matrix

variable {σ K L β : Type*} [Field K] [Field L]

/-- Map an entire vector list by one field homomorphism. -/
def mapList (φ : K →+* L) (Δ : ℕ → β → K) : ℕ → β → L :=
  fun i j => φ (Δ i j)

/-- Map each coefficient of each series in a vector list. -/
def mapSeries (φ : K →+* L) (Δ : ℕ → β → MvPowerSeries σ K) :
    ℕ → β → MvPowerSeries σ L :=
  fun i j => MvPowerSeries.map φ (Δ i j)

theorem mapList_zero (φ : K →+* L) {Δ : ℕ → β → K} {i : ℕ} :
    mapList φ Δ i = 0 ↔ Δ i = 0 := by
  constructor
  · intro h
    funext j
    exact φ.injective ((congrFun h j).trans (map_zero φ).symm)
  · intro h
    funext j
    simp [mapList, h]

theorem extract_map (φ : K →+* L) (Δ : ℕ → β → MvPowerSeries σ K)
    (d : σ →₀ ℕ) :
    extract d (mapSeries φ Δ) = mapList φ (extract d Δ) := by
  funext i j
  exact coeff_map φ d (Δ i j)

variable {Δ : ℕ → β → MvPowerSeries σ K} {N i₀ bound j : ℕ} {d : σ →₀ ℕ}

theorem Selected.map (h : Selected Δ N i₀ bound d j) (φ : K →+* L) :
    Selected (mapSeries φ Δ) N i₀ bound d j := by
  refine ⟨h.degree, h.above, h.index, ?_, ?_, ?_⟩
  · rw [extract_map, ne_eq, mapList_zero]
    exact h.witness
  · intro i hi
    rw [extract_map, mapList_zero]
    exact h.first i hi
  · intro i hi r a ha
    unfold mapSeries
    rw [coeff_map, h.lower i hi r _ ha, map_zero]

variable [Fintype β]

theorem state_map (φ : K →+* L) (A : ℕ → Matrix β β K) (u : ℕ → β → K) (i : ℕ) :
    state (fun j => (A j).map φ) (mapList φ u) i = mapList φ (state A u) i := by
  induction i with
  | zero =>
    funext r
    exact (map_zero φ).symm
  | succ i ih =>
    rw [state, ih]
    funext r
    simp only [mapList, state, mulVec, dotProduct, Pi.add_apply, Matrix.map_apply, map_sum,
      map_mul, map_add]

/-- The recurrence in every embedding has the same nonzero selected
state coordinate, and retains the zero terminal state. -/
theorem selected_coordinate [DecidableEq β] {A : ℕ → Matrix β β (MvPowerSeries σ K)}
    (sel : Selected Δ N i₀ bound d j) (hinv : ∀ i, i < N → ∃ B, B * A i = 1)
    (hend : state A Δ N = 0) :
    ∃ r : β, ∀ {L : Type*} [Field L] (φ : K →+* L),
      let B := fun i => (center A i).map φ
      let u := extract d (mapSeries φ Δ)
      Selected (mapSeries φ Δ) N i₀ bound d j ∧
      state B u (j+1) = B j *ᵥ u j ∧
      state B u (j+1) r ≠ 0 ∧ state B u N = 0 := by
  obtain ⟨_, _, _, hn, he⟩ := selected_recurrence sel hinv hend
  obtain ⟨r, hr⟩ : ∃ r, state (center A) (extract d Δ) (j+1) r ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  refine ⟨r, ?_⟩
  intro L inst φ
  refine ⟨sel.map φ, first_state _ _ _ (sel.map φ).first, ?_, ?_⟩
  · dsimp only
    rw [extract_map, state_map]
    intro hz
    exact hr (φ.injective (hz.trans (map_zero φ).symm))
  · dsimp only
    rw [extract_map, state_map, mapList_zero]
    exact he

end GuardTaylor
