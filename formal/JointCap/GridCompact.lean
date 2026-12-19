import JointCap.GridSection

/-! Choosing all bounds from the compact carrier and the compact family.
The projection bound and duration bounds are attained extrema. -/

noncomputable section

open MeasureTheory

namespace JointCap

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace V] [BorelSpace V] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure V} [IsProbabilityMeasure μ] {K : Set (V →L[ℝ] E)}
  {X : Set V} {a : Family V}

theorem compact_grid_comparison (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hx : ∀ᵐ x ∂μ, x ∈ X) :
    ∃ R H M : ℝ, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧
      IsGreatest (Set.range a.duration) H ∧ IsGreatest ((fun P : V →L[ℝ] E => ‖P‖) '' K) M ∧
      ∀ n : ℝ, 0 < n → ∃ b : Family V, Family.First a n b ∧
        ∀ P ∈ K, ∀ o : Fin (Module.finrank ℝ E) → ℝ,
          let d := Module.finrank ℝ E
          let k := orthoCube b P n o
          GridWindows b P R n (n + H) k (cubeBudget d (cubeSide d) R M) ∧
            EntropyGap (orthoHistogram μ P n o) (gridMass b k) (cubeGapBound d R M) := by
  have hi := Finset.nonempty_of_sum_ne_zero (ha.total.trans_ne one_ne_zero)
  obtain ⟨i, _, hlo⟩ := Finset.exists_min_image Finset.univ a.duration hi
  obtain ⟨j, _, hhi⟩ := Finset.exists_max_image Finset.univ a.duration hi
  obtain ⟨P, hP, hM⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  obtain ⟨z, _, hz⟩ := hX.exists_isMaxOn hx.exists continuous_norm.continuousOn
  let R := max 1 ‖z‖
  have hR : 1 ≤ R := le_max_left _ _
  have hb : ∀ x ∈ X, ‖x‖ ≤ R := fun _ hx' => (hz hx').trans (le_max_right _ _)
  have hu : ∀ Q ∈ K, ‖Q‖ ≤ ‖P‖ := fun _ hQ => hM hQ
  refine ⟨R, a.duration j, ‖P‖, hR, hb, ⟨⟨j, rfl⟩, ?_⟩, ⟨⟨P, hP, rfl⟩, ?_⟩, ?_⟩
  · rintro _ ⟨l, rfl⟩
    exact hhi l (Finset.mem_univ l)
  · rintro _ ⟨Q, hQ, rfl⟩
    exact hu Q hQ
  · intro n hn
    exact stopped_grid_comparison ha hp (ht i) (fun l => hlo l (Finset.mem_univ l))
      (fun l => hhi l (Finset.mem_univ l)) (zero_le_one.trans hR)
      (hx.mono fun x hx' => hb x hx') hu hn

end JointCap
