import AnalyticSpectrum.Uncross.Duality

/-! Exact scalar minimax with attainment on the flag side.
We record a threshold result with minimal boundedness assumptions, followed
by an ordinary real-valued minimax statement under a common upper bound. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open Finset

variable {X : Type*} {J : Type*}

/-- All attained minima of finite probability mixtures. The maximizing
mixture need not exist, so the dual value is the supremum of this set. -/
def mixedMinima (g : J → X → ℝ) : Set ℝ :=
  {m | ∃ (s : Finset J) (θ : s → ℝ), (∀ i, 0 ≤ θ i) ∧ (∑ i, θ i = 1) ∧
    ∃ x : X, (∑ i, θ i * g i x) = m ∧ ∀ y : X, m ≤ ∑ i, θ i * g i y}

section Minimum

variable [MetricSpace X] [CompactSpace X] [Nonempty X] {g : J → X → ℝ}

theorem mixedMinima_nonempty [Nonempty J] (hg : ∀ i, LowerSemicontinuous (g i)) :
    (mixedMinima g).Nonempty := by
  classical
  let j := Classical.arbitrary J
  let s : Finset J := {j}
  let θ : s → ℝ := fun _ => 1
  have hn : ∀ i, 0 ≤ θ i := fun _ => zero_le_one
  have ht : ∑ i, θ i = 1 := by simp [θ, s]
  obtain ⟨x, hx⟩ := weighted_minimum (g := fun i : s => g i) (fun i => hg i) hn
  exact ⟨_, s, θ, hn, ht, x, rfl, hx⟩

theorem mixed_iff_upper_bound (hg : ∀ i, LowerSemicontinuous (g i)) {r : ℝ} :
    Mixed g (fun _ => r) ↔ r ∈ upperBounds (mixedMinima g) := by
  rw [mixed_constant]
  constructor
  · intro h m hm
    obtain ⟨s, θ, hn, ht, _, _, hmin⟩ := hm
    obtain ⟨x, hx⟩ := h s θ hn ht
    exact (hmin x).trans hx
  · intro h s θ hn ht
    obtain ⟨x, hx⟩ := weighted_minimum (g := fun i : s => g i) (fun i => hg i) hn
    exact ⟨x, h ⟨s, θ, hn, ht, x, rfl, hx⟩⟩

omit [MetricSpace X] [CompactSpace X] [Nonempty X] in
theorem mixedMinima_bounded_at {x : X} {r : ℝ} (h : ∀ i, g i x ≤ r) :
    r ∈ upperBounds (mixedMinima g) := by
  intro m hm
  obtain ⟨s, θ, hn, ht, _, _, hmin⟩ := hm
  calc
    m ≤ ∑ i, θ i * g i x := hmin x
    _ ≤ ∑ i, θ i * r := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hn i))
    _ = r := by rw [← Finset.sum_mul, ht, one_mul]

end Minimum

variable [Lattice X] [OrderTop X] {D : Dimension X} (P : Profile D)

/-- Threshold formulation avoids assigning a real supremum to unbounded
families of values at competing flags. -/
def Profile.flagBounds (P : Profile D) (g : J → X → ℝ) : Set ℝ :=
  {r | ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
    ∀ i, ∑ y ∈ t, b y * g i y ≤ r}

def Profile.flagValues (P : Profile D) (g : J → X → ℝ) : Set ℝ :=
  {r | ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
    r = sSup (Set.range fun i => ∑ y ∈ t, b y * g i y)}

section Threshold

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [OrderClosedTopology X] [Nonempty J] {g : J → X → ℝ}

theorem Profile.threshold_minimax (hc : Continuous D.score) (op : Operations X)
    (hg : ∀ i, LowerSemicontinuous (g i)) (hi : ∀ i, Test (g i))
    (hs : ∀ i, Submodular (g i)) (hp : ∀ i, P.Compatible (g i))
    (hb : BddAbove (mixedMinima g)) :
    IsLeast (P.flagBounds g) (sSup (mixedMinima g)) := by
  have he : P.flagBounds g = upperBounds (mixedMinima g) := by
    ext r
    exact (P.mixed_iff_flag (v := fun _ => r) hc op hg hi hs hp).symm.trans
      (mixed_iff_upper_bound hg)
  rw [he]
  exact ⟨fun _ hy => le_csSup hb hy, fun _ hu => csSup_le (mixedMinima_nonempty hg) hu⟩

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [OrderClosedTopology X] in
theorem Profile.threshold_to_value {r M : ℝ} (hu : ∀ i x, g i x ≤ M)
    (hr : IsLeast (P.flagBounds g) r) : IsLeast (P.flagValues g) r := by
  have hb (t : Finset X) (b : X → ℝ) (ht : ShortFlag P t b) :
      BddAbove (Set.range fun i => ∑ y ∈ t, b y * g i y) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    calc
      _ ≤ ∑ y ∈ t, b y * M :=
        sum_le_sum (fun y hy => mul_le_mul_of_nonneg_left (hu i y) (ht.positive y hy).le)
      _ = M := by rw [← Finset.sum_mul, ht.total, one_mul]
  have hlow (t : Finset X) (b : X → ℝ) (ht : ShortFlag P t b) :
      r ≤ sSup (Set.range fun i => ∑ y ∈ t, b y * g i y) :=
    hr.2 ⟨t, b, ht, fun i => le_csSup (hb t b ht) ⟨i, rfl⟩⟩
  constructor
  · obtain ⟨t, b, ht, h⟩ := hr.1
    refine ⟨t, b, ht, le_antisymm (hlow t b ht) ?_⟩
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨i, rfl⟩
    exact h i
  · rintro _ ⟨t, b, ht, rfl⟩
    exact hlow t b ht

theorem Profile.attained_minimax (hc : Continuous D.score) (op : Operations X)
    (hg : ∀ i, LowerSemicontinuous (g i)) (hi : ∀ i, Test (g i))
    (hs : ∀ i, Submodular (g i)) (hp : ∀ i, P.Compatible (g i))
    {M : ℝ} (hu : ∀ i x, g i x ≤ M) :
    IsLeast (P.flagValues g) (sSup (mixedMinima g)) :=
  P.threshold_to_value hu (P.threshold_minimax hc op hg hi hs hp
    ⟨M, mixedMinima_bounded_at (fun i => hu i ⊤)⟩)

end Threshold

end AnalyticSpectrum.Uncross
