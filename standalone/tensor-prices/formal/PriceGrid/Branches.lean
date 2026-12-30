module

public import PriceGrid.Walsh

/-!
# Grid outputs

The normalized local matrices are applied separately at the check cells.
The independent copies of the code and the extra pairs are normalized
jointly by the square root of the number of frames. We prove the exact
branch amplitudes, their common mass, and equal probability of all
tuples of outcomes, allowing arbitrary unit phases on the input.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (C : AddSubgroup ((j : J) → A j)) (u : J → ℝ)
variable [Fintype J] (P : ∀ j, Port (A j)) [Fintype Z] (σ : Z → Outcome C u)

def jointSign (x : Frame g C) : ℂ :=
  ∏ z, sign ((σ z).2 (router C u P (readRow g C x z)).2)

theorem jointSign_cases (x : Frame g C) :
    jointSign g C u P σ x = 1 ∨ jointSign g C u P σ x = -1 := by
  apply Finset.prod_induction _ (fun v : ℂ => v = 1 ∨ v = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · exact Or.inl rfl
  · intro z _
    cases (σ z).2 (router C u P (readRow g C x z)).2 <;> simp [sign]

variable [Fintype O] [∀ j, Fintype (A j)]

def rawBranch (f : Frame g C → ℂ) (y : Boundary g A) : ℂ :=
  ∑ c : O → C, f (c,y) * ∏ z, matrix C u P (σ z) (readRow g C (c,y) z)

def amplitude (f : Frame g C → ℂ) (y : Boundary g A) : ℂ :=
  ∑ c : O → C, (f (c,y) / (Real.sqrt (Fintype.card (Frame g C)) : ℂ)) *
    ∏ z, instrument C u P (σ z) (readRow g C (c,y) z)

theorem rawBranch_eq (f : Frame g C → ℂ) (y : Boundary g A) :
    rawBranch g C u P σ f y =
      coefficient g C P (fun z => (σ z).1) (fun x => f x * jointSign g C u P σ x) y := by
  apply Finset.sum_congr rfl
  intro c _
  simp only [matrix, Fintype.prod_ite_zero, mul_ite, mul_zero, jointSign, funext_iff, checks]

theorem amplitude_eq (f : Frame g C → ℂ) (y : Boundary g A) :
    amplitude g C u P σ f y = rawBranch g C u P σ f y /
      ((Real.sqrt (Fintype.card (Frame g C)) : ℂ) *
       (Real.sqrt (Fintype.card (SignTable C u)) : ℂ) ^ Fintype.card Z) := by
  simp only [amplitude, instrument, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, div_mul_div_comm, ← Finset.sum_div, rawBranch]

/-- With all input coefficients one the unnormalized output is signed
on exactly the syndrome support and zero elsewhere. -/
theorem branch_signed (hu : Function.Injective u) {height : Z → ℝ}
    (hg : Ordered g u height) (y : Boundary g A) :
    if y ∈ external g C P (fun z => (σ z).1)
      then rawBranch g C u P σ (fun _ => 1) y = 1 ∨ rawBranch g C u P σ (fun _ => 1) y = -1
      else rawBranch g C u P σ (fun _ => 1) y = 0 := by
  split
  next hy =>
    obtain ⟨c,hc⟩ := hy
    rw [rawBranch_eq, coefficient_of_check g C u P _ hu hg _ y c hc, one_mul]
    exact jointSign_cases g C u P σ _
  next hy =>
    have he : ∀ c, checks g C P (c,y) ≠ (fun z => (σ z).1) := fun c hc => hy ⟨c,hc⟩
    simp [rawBranch_eq, coefficient, he]

theorem raw_mass (hu : Function.Injective u) {height : Z → ℝ}
    (hg : Ordered g u height) (f : Frame g C → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑ y, ‖rawBranch g C u P σ f y‖ ^ 2 =
      (alphabetIndex C : ℝ) ^ (Fintype.card Z - Fintype.card O) := by
  simp only [rawBranch_eq]
  apply total_mass g C u P _ hu hg
  intro x
  simp [hf, jointSign, norm_prod]

include P in
theorem frame_count (hu : Function.Injective u) {height : Z → ℝ}
    (hg : Ordered g u height) :
    Fintype.card (Frame g C) * Fintype.card (SignTable C u) ^ Fintype.card Z =
      Fintype.card (Z → Outcome C u) *
        alphabetIndex C ^ (Fintype.card Z - Fintype.card O) := by
  have hc := Fintype.card_congr (Equiv.ofBijective _ (scan_bijective g C u P hu hg))
  conv_rhs at hc =>
    rw [Fintype.card_prod, card_boundary, card_digit_alphabet C u P hu,
      Fintype.card_fun (α := Z)]
  rw [hc, Fintype.card_fun (α := Z), Fintype.card_prod, mul_pow]
  exact mul_right_comm _ _ _

include P in
omit [Fintype O] [Fintype Z] in
theorem alphabetIndex_pos (hu : Function.Injective u) : 0 < alphabetIndex C := by
  rw [← card_digit_alphabet C u P hu]
  exact Fintype.card_pos

/-- Exact probability of every output label. -/
theorem branch_probability (hu : Function.Injective u) {height : Z → ℝ}
    (hg : Ordered g u height) (f : Frame g C → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑ y, ‖amplitude g C u P σ f y‖ ^ 2 = 1 / (Fintype.card (Z → Outcome C u) : ℝ) := by
  have hpos : (alphabetIndex C : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (alphabetIndex_pos C u P hu).ne'
  have hc := congrArg Nat.cast (α := ℕ) (β := ℝ) (frame_count g C u P hu hg)
  simp only [Nat.cast_mul, Nat.cast_pow] at hc
  have hq : (Real.sqrt (Fintype.card (SignTable C u)) ^ Fintype.card Z) ^ 2 =
      (Fintype.card (SignTable C u) : ℝ) ^ Fintype.card Z := by
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [amplitude_eq, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, hq,
    Real.sq_sqrt (Nat.cast_nonneg _), ← Finset.sum_div, hc]
  rw [raw_mass g C u P σ hu hg f hf, mul_comm, ← div_div,
    div_self (pow_ne_zero _ hpos)]
end PhasePrices.Grid
