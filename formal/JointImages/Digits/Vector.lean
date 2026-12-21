import JointImages.Digits.Uniform

/-!
# The vector digit lemma

Different alphabets of columns and different targets are permitted.
The ball constant precedes the choice of ε. All the indicated ranks are
computed in the corresponding real span, including the zero space.
-/

open Filter Finset
noncomputable section
namespace JointImages.Digits

variable {F : Type*} [Fintype F] [DecidableEq F]
  {I : F → Type*} [∀ f, Fintype (I f)] [∀ f, DecidableEq (I f)]
  {E : F → Type*} [∀ f, NormedAddCommGroup (E f)] [∀ f, NormedSpace ℝ (E f)]
  [∀ f, FiniteDimensional ℝ (E f)] [∀ f, MeasurableSpace (E f)]
  [∀ f, OpensMeasurableSpace (E f)]

/-- The probability is that of the genuine pushforward of independent
uniform scalar digits. There is one digit set for all the supplied families. -/
theorem vector_digits (v : ∀ f, I f → E f) (C : F → ℝ) :
    ∃ K : ℕ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℝ, ∃ ha : A.Nonempty,
        (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) ∧ Separated ((2 : ℝ) ^ n)⁻¹ A ∧
        (2 : ℝ) ^ ((1 - ε) * n) ≤ A.card ∧ ∀ f,
        (outputLaw (v f) ha).support.ncard ≤ 2 ^ (n * imageRank (v f)) ∧
        ∀ y : E f, ((outputLaw (v f) ha).toMeasure
          (Metric.closedBall y (C f * ((2 : ℝ) ^ n)⁻¹))).toReal ≤
            (K : ℝ) / (A.card : ℝ) ^ imageRank (v f) := by
  let B := fun f => chooseFrame (v f)
  let K := (∑ f, (B f).cost (C f)) + 1
  refine ⟨K, Nat.succ_pos _, ?_⟩
  intro ε hε hε'
  let rows : (j : Σ f, ↥(B f).active) → I j.1 → ℝ := fun j => (B j.1).row j.2
  filter_upwards [scalar_digits (F := Σ f, ↥(B f).active) (I := fun j => I j.1) rows hε hε'] with n hn
  obtain ⟨A, hA, hs, hcard, ho⟩ := hn
  have ha : A.Nonempty := by
    have hp : (0 : ℝ) < A.card := lt_of_lt_of_le (by positivity) hcard
    exact card_pos.mp (by exact_mod_cast hp)
  refine ⟨A, ha, hA, hs, hcard, fun f => ⟨?_, fun y => ?_⟩⟩
  · rw [output_support, Set.ncard_coe_finset, pow_mul]
    exact (B f).exact_count (fun j => ho ⟨f, j⟩)
  · have hk : (B f).cost (C f) ≤ K := by
      exact Nat.le_succ_of_le (single_le_sum (f := fun i => (B i).cost (C i))
        (fun _ _ => Nat.zero_le _) (mem_univ f))
    exact ((B f).probability ha (C f) (by positivity) hs y).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity))

end JointImages.Digits
