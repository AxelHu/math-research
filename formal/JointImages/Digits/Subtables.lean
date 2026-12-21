import JointImages.Digits.Vector

/-!
# Simultaneous tests on every active subfamily

One row of the menu gives the image columns in the target of one map.
One table works for every row and every subset of its labels.
-/

open Filter
noncomputable section
namespace JointImages.Digits

/-- The three requirements on the scalar alphabet at a given scale. -/
def Admissible (A : Finset ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) ∧ Separated ((2 : ℝ) ^ n)⁻¹ A ∧
    (2 : ℝ) ^ ((1 - ε) * n) ≤ A.card

/-- Exact support and an actual probability on every closed ball. -/
def Controls {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] {A : Finset ℝ} (ha : A.Nonempty)
    (n : ℕ) (K C : ℝ) (v : I → E) : Prop :=
  (outputLaw v ha).support.ncard ≤ 2 ^ (n * imageRank v) ∧
    ∀ y : E, ((outputLaw v ha).toMeasure
      (Metric.closedBall y (C * ((2 : ℝ) ^ n)⁻¹))).toReal ≤
        K / (A.card : ℝ) ^ imageRank v

variable {F : Type*} [Fintype F] [DecidableEq F]
  {I : F → Type*} [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)]
  {E : F → Type*} [∀ f, NormedAddCommGroup (E f)] [∀ f, NormedSpace ℝ (E f)]
  [∀ f, FiniteDimensional ℝ (E f)] [∀ f, MeasurableSpace (E f)]
  [∀ f, OpensMeasurableSpace (E f)]

/-- Uniformity includes the empty active set, repeated columns, and the
zero map. The cost K is fixed before the precision ε is chosen. -/
theorem all_subtables (v : ∀ f, I f → E f) (C : F → ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ, ∃ ha : A.Nonempty,
        Admissible A n ε ∧ ∀ f, ∀ S : Finset (I f),
          Controls ha n K (C f) (fun i : ↥S => v f i) := by
  let G := Σ f, Finset (I f)
  obtain ⟨K, hK, h⟩ := vector_digits (F := G) (I := fun g => ↥g.2) (E := fun g => E g.1)
    (fun g i => v g.1 i) (fun g => C g.1)
  refine ⟨K, hK, fun ε hε hε' => ?_⟩
  filter_upwards [h ε hε hε'] with n hn
  obtain ⟨A, ha, hu, hs, hc, ht⟩ := hn
  exact ⟨A, ha, ⟨hu, hs, hc⟩, fun f S => ht ⟨f, S⟩⟩

end JointImages.Digits
