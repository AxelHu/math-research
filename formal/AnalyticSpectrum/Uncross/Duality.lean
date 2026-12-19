import AnalyticSpectrum.Uncross.Quotient
import AnalyticSpectrum.Uncross.Mixed

/-! The finite-mixture criterion is equivalent to domination by one short
flag. The minimizing side is attained. The mixture side is a supremum and
is not assumed to have a maximizing mixture. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} {J : Type*} {g : J → X → ℝ} {v : J → ℝ}

theorem mixed_constant {r : ℝ} : Mixed g (fun _ => r) ↔
    ∀ (s : Finset J) (θ : s → ℝ), (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 →
      ∃ x : X, (∑ i, θ i * g i x) ≤ r := by
  constructor
  · intro h s θ hn ht
    simpa only [← Finset.sum_mul, ht, one_mul] using h s θ hn ht
  · intro h s θ hn ht
    rw [← Finset.sum_mul, ht, one_mul]
    exact h s θ hn ht

variable [Lattice X] [OrderTop X] {D : Dimension X} {P : Profile D}

/-- The converse is elementary and does not require compactness. -/
theorem ShortFlag.mixed {t : Finset X} {b : X → ℝ} (h : ShortFlag P t b)
    (hb : ∀ i, ∑ y ∈ t, b y * g i y ≤ v i) : Mixed g v := by
  intro s θ hθ _
  have hne : t.Nonempty := by
    by_contra! he
    have ht := h.total
    simp [he] at ht
  by_contra! hbad
  have hlt : (∑ y ∈ t, b y * ∑ i, θ i * v i) < ∑ y ∈ t, b y * ∑ i, θ i * g i y :=
    sum_lt_sum_of_nonempty hne (fun y hy => mul_lt_mul_of_pos_left (hbad y) (h.positive y hy))
  rw [← Finset.sum_mul, h.total, one_mul] at hlt
  apply hlt.not_ge
  calc
    _ = ∑ i, θ i * ∑ y ∈ t, b y * g i y := by
      simp only [Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _
    _ ≤ _ := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hb i) (hθ i))

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [OrderClosedTopology X]

theorem Profile.mixed_iff_flag (P : Profile D) (hc : Continuous D.score) (op : Operations X)
    (hg : ∀ i, LowerSemicontinuous (g i)) (hi : ∀ i, Test (g i))
    (hs : ∀ i, Submodular (g i)) (hp : ∀ i, P.Compatible (g i)) :
    Mixed g v ↔ ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * g i y ≤ v i := by
  constructor
  · intro h
    obtain ⟨ξ, hξ⟩ := h.feasible hg hi
    obtain ⟨t, b, htb, hbd⟩ := P.short_flag hc op ξ g hg hi hs hp
    exact ⟨t, b, htb, fun i => (hbd i).trans (hξ i)⟩
  · rintro ⟨t, b, ht, hb⟩
    exact ht.mixed hb

/-- Section 7, from the finite-mixture test to a short flag, and back. -/
theorem Profile.quotient_duality (P : Profile D) (hd : Continuous D.dim) (op : Operations X)
    (e : J → X → ℝ) (c : J → ℝ) (r : ℝ)
    (hr : LowerSemicontinuous (fun x => (P.rank x : ℝ)))
    (hr' : Submodular (fun x => (P.rank x : ℝ)))
    (he : ∀ i, LowerSemicontinuous (e i)) (he' : ∀ i, Submodular (e i))
    (ha : ∀ i, Antitone (e i)) (hl : ∀ i, QuotientLoss D (e i)) :
    (∀ (s : Finset J) (θ : s → ℝ), (∀ i, 0 ≤ θ i) → ∑ i, θ i = 1 →
      ∃ x : X, (∑ i, θ i * (P.rank x + e i x - c i)) ≤ r) ↔
    ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * (P.rank y + e i y - c i) ≤ r := by
  let F : J → X → ℝ := fun i => P.objective (e i) (c i)
  have hobj (i : J) : LowerSemicontinuous (F i) := by
    change LowerSemicontinuous (fun x => (P.rank x : ℝ) + e i x - c i)
    simp only [sub_eq_add_neg]
    exact (hr.add (he i)).add lowerSemicontinuous_const
  have ht (i : J) : Test (F i) := P.objective_test (c i) (ha i) (hl i) (hobj i)
  constructor
  · intro h
    have hm : Mixed F (fun _ => r) := mixed_constant.mpr h
    obtain ⟨ξ, hξ⟩ := hm.feasible hobj ht
    obtain ⟨t, b, htb, hbd⟩ := P.quotient_flag hd op ξ e c hr hr' he he' ha hl
    exact ⟨t, b, htb, fun i => (hbd i).trans (hξ i)⟩
  · rintro ⟨t, b, ht', hb⟩
    exact (mixed_constant (g := F) (r := r)).mp (ht'.mixed hb)

end AnalyticSpectrum.Uncross
