import AnalyticSpectrum.Uncross.Sharp

/-! The objective from the flag duality argument.
A bound on entropy loss by codimension implies both tie rules and
integrability. Neither of these is needed as an extra input. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

variable {X : Type*} [Lattice X] {D : Dimension X} {J : Type*}

def QuotientLoss (D : Dimension X) (e : X → ℝ) : Prop :=
  ∀ ⦃x y⦄, x ≤ y → e x - e y ≤ (D.dim y : ℝ) - D.dim x

namespace Profile

variable (P : Profile D)

/-- Rank plus quotient entropy dimension, less a law-dependent constant. -/
def objective (e : X → ℝ) (c : ℝ) (x : X) : ℝ := P.rank x + e x - c

theorem objective_compatible {e : X → ℝ} (c : ℝ) (ha : Antitone e) (hl : QuotientLoss D e) :
    P.Compatible (P.objective e c) := by
  constructor
  · intro x y h he
    unfold objective
    rw [he]
    linarith [ha h]
  · intro x y h he
    have hx : (P.rank x : ℝ) + P.nullity x = D.dim x := by exact_mod_cast P.split x
    have hy : (P.rank y : ℝ) + P.nullity y = D.dim y := by exact_mod_cast P.split y
    rw [he] at hx
    unfold objective
    linarith [hl h]

theorem objective_submodular {e : X → ℝ} (c : ℝ) (hr : Submodular (fun x => (P.rank x : ℝ)))
    (he : Submodular e) : Submodular (P.objective e c) := by
  intro x y
  unfold objective
  linarith [hr x y, he x y]

variable [OrderTop X] [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] in
theorem objective_test {e : X → ℝ} (c : ℝ) (ha : Antitone e) (hl : QuotientLoss D e)
    (hc : LowerSemicontinuous (P.objective e c)) : Test (P.objective e c) := by
  intro μ _
  let M : ℝ := P.rank ⊤ + (D.dim ⊤ : ℝ) + |e ⊤ - c|
  refine (integrable_const M).mono' hc.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hr : (P.rank x : ℝ) ≤ P.rank ⊤ := Nat.cast_le.mpr (P.rank_mono le_top)
  have hrx : (0 : ℝ) ≤ P.rank x := Nat.cast_nonneg _
  have hdx : (0 : ℝ) ≤ D.dim x := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ D.dim ⊤ := Nat.cast_nonneg _
  have h : x ≤ (⊤ : X) := le_top
  rw [Real.norm_eq_abs, abs_le]
  unfold objective M
  constructor <;> linarith [ha h, hl h, neg_le_abs (e ⊤ - c), le_abs_self (e ⊤ - c)]

variable [OrderClosedTopology X]

/-- Short-flag reduction under the separate geometric inputs used in
Section 7. Costs may vary freely between objectives. -/
theorem quotient_flag (hd : Continuous D.dim) (op : Operations X) (ξ : ProbabilityMeasure X)
    (e : J → X → ℝ) (c : J → ℝ)
    (hr : LowerSemicontinuous (fun x => (P.rank x : ℝ)))
    (hr' : Submodular (fun x => (P.rank x : ℝ)))
    (he : ∀ i, LowerSemicontinuous (e i)) (he' : ∀ i, Submodular (e i))
    (ha : ∀ i, Antitone (e i)) (hl : ∀ i, QuotientLoss D (e i)) :
    ∃ t : Finset X, ∃ b : X → ℝ, ShortFlag P t b ∧
      ∀ i, ∑ y ∈ t, b y * (P.rank y + e i y - c i) ≤
        ∫ x, (P.rank x + e i x - c i) ∂(ξ : Measure X) := by
  have hdim : Continuous (fun x => (D.dim x : ℝ)) :=
    (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).comp hd
  have hc : Continuous D.score := hdim.pow 2
  have hobj (i : J) : LowerSemicontinuous (P.objective (e i) (c i)) := by
    change LowerSemicontinuous (fun x => (P.rank x : ℝ) + e i x - c i)
    simp only [sub_eq_add_neg]
    exact (hr.add (he i)).add lowerSemicontinuous_const
  exact P.short_flag hc op ξ (fun i => P.objective (e i) (c i)) hobj
    (fun i => P.objective_test (c i) (ha i) (hl i) (hobj i))
    (fun i => P.objective_submodular (c i) hr' (he' i))
    (fun i => P.objective_compatible (c i) (ha i) (hl i))

end Profile

end AnalyticSpectrum.Uncross
