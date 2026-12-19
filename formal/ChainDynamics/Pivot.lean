import ChainDynamics.Mass

/-! Greedy deletion of a point of almost minimum incompatible degree.
The square of the discarded mass at each pivot is charged to disjoint
parts of the original crossing mass. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

private theorem quota {n u v p q : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
    (h₁ : u ^ 2 ≤ n * p) (h₂ : v ^ 2 + p ≤ q) :
    (u + v) ^ 2 ≤ (n + 1) * q := by
  rcases hn.eq_or_lt with h | h
  · subst n
    have hu : u = 0 := by nlinarith
    subst u
    nlinarith
  · have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ n + 1 by linarith)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ n * (n + 1) by positivity)
    apply le_of_mul_le_mul_left _ h
    nlinarith only [h₃, h₄, sq_nonneg (u - n * v)]

variable {X : Type*} [Lattice X] [MeasurableSpace X]
    (μ : ProbabilityMeasure X) {s : Set X}

def rest (s : Set X) (x : X) : Set X := (s \ neighbors s x) \ {x}

omit [MeasurableSpace X] in
theorem rest_comparable {x y : X} (hy : y ∈ rest s x) : x ≤ y ∨ y ≤ x := by
  by_contra h
  exact hy.1.2 ⟨hy.1.1, h⟩

theorem pivot [MeasurableSingletonClass X] (hm : MeasurableSet (crossings X))
    (hs : MeasurableSet s) (hne : s.Nonempty) {δ : ℝ} (hδ : 0 < δ) :
    ∃ x ∈ s, ∃ v : ℝ, 0 ≤ v ∧ degree μ s x ≤ v + δ ∧
      v ^ 2 + crossingMass μ (rest s x) ≤ crossingMass μ s := by
  let b := sInf (degree μ s '' s)
  have hset : (degree μ s '' s).Nonempty := hne.image _
  have hlow : ∀ y ∈ degree μ s '' s, 0 ≤ y := by
    rintro _ ⟨x, _, rfl⟩
    exact degree_nonneg μ x
  have hb : 0 ≤ b := le_csInf hset hlow
  have hle : ∀ x ∈ s, b ≤ degree μ s x :=
    fun x hx => csInf_le ⟨0, hlow⟩ ⟨x, hx, rfl⟩
  obtain ⟨_, ⟨x, hx, rfl⟩, hclose⟩ :=
    exists_lt_of_csInf_lt hset (show b < b + δ by linarith)
  refine ⟨x, hx, b, hb, hclose.le, ?_⟩
  have ht := hs.diff (neighbors_measurable hm hs x)
  have hc := crossingMass_mono μ hm ht (ht.diff (measurableSet_singleton x)) Set.diff_subset
  have hsq := mul_le_mul_of_nonneg_right (hle x hx) hb
  unfold rest
  nlinarith [crossingMass_remove μ hm hs hle x]

theorem rest_loss {x : X} (t : Finset X) [DecidableEq X] :
    (μ : Measure X).real (s \ ↑(insert x t)) ≤
      (μ : Measure X).real (rest s x \ (t : Set X)) + degree μ s x := by
  have hsub : s \ ↑(insert x t) ⊆ (rest s x \ (t : Set X)) ∪ neighbors s x := by
    intro y hy
    by_cases h : y ∈ neighbors s x
    · exact Or.inr h
    · have hne : y ≠ x := fun he => hy.2 (mem_insert.mpr (Or.inl he))
      have hny : y ∉ t := fun ht => hy.2 (mem_insert.mpr (Or.inr ht))
      exact Or.inl ⟨⟨⟨hy.1, h⟩, hne⟩, hny⟩
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

omit [MeasurableSpace X] in
theorem ordered_insert [DecidableEq X] {x : X} {t : Finset X} (ht : Ordered (t : Set X))
    (hsub : (t : Set X) ⊆ rest s x) : Ordered (↑(insert x t) : Set X) := by
  intro y hy z hz
  rcases mem_insert.mp hy with he | hyt
  · subst y
    rcases mem_insert.mp hz with he' | hzt
    · subst z
      exact Or.inl le_rfl
    · exact rest_comparable (hsub hzt)
  · rcases mem_insert.mp hz with he' | hzt
    · subst z
      exact (rest_comparable (hsub hyt)).symm
    · exact ht y hyt z hzt

namespace Dimension

variable (D : Dimension X) [MeasurableSingletonClass X]

theorem approximate_chain (hm : MeasurableSet (crossings X)) {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) : ∀ (F : Finset ℕ), F.card ≤ n →
      ∀ s : Set X, MeasurableSet s → (∀ x ∈ s, D.dim x ∈ F) →
      ∃ t : Finset X, (t : Set X) ⊆ s ∧ Ordered (t : Set X) ∧
        ∃ u : ℝ, 0 ≤ u ∧ u ^ 2 ≤ (n : ℝ) * crossingMass μ s ∧
          (μ : Measure X).real (s \ (t : Set X)) ≤ u + n * δ := by
  classical
  induction n with
  | zero =>
    intro F hF s _ hd
    have he : s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have : F.Nonempty := ⟨_, hd x hx⟩
      exact (Nat.not_lt_of_ge hF) (card_pos.mpr this)
    subst s
    exact ⟨∅, by simp, by simp [Ordered], 0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    intro F hF s hs hd
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨∅, by simp, by simp [Ordered], 0, le_rfl, ?_, ?_⟩
      · simpa only [zero_pow (by decide : 2 ≠ 0)] using
          mul_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1)) (crossingMass_nonneg μ (s := ∅))
      · simp
        positivity
    obtain ⟨x, hx, v, hv, hδv, hsq⟩ := pivot μ hm hs hne hδ
    have hsub : ∀ y ∈ rest s x, D.dim y ∈ F.erase (D.dim x) := by
      intro y hy
      have hne' : D.dim y ≠ D.dim x := by
        intro he
        exact hy.2 (D.eq_of_comparable (rest_comparable hy) he.symm).symm
      exact mem_erase.mpr ⟨hne', hd _ hy.1.1⟩
    have hcard : (F.erase (D.dim x)).card ≤ n := by
      rw [card_erase_of_mem (hd _ hx)]
      omega
    have hr : MeasurableSet (rest s x) :=
      (hs.diff (neighbors_measurable hm hs x)).diff (measurableSet_singleton x)
    obtain ⟨t, ht, ho, u, hu, husq, hl⟩ := ih _ hcard _ hr hsub
    refine ⟨insert x t, ?_, ordered_insert ho ht, u + v, add_nonneg hu hv, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with he | hy
      · exact he.symm ▸ hx
      · exact (ht hy).1.1
    · rw [Nat.cast_succ]
      exact quota (Nat.cast_nonneg n) (crossingMass_nonneg μ) husq hsq
    · rw [Nat.cast_succ]
      linarith [rest_loss μ (s := s) (x := x) t]

end Dimension

end AnalyticSpectrum.Uncross
