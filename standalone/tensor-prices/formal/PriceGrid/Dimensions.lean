module

public import PriceGrid.Main

/-!
# Exact dimensions in the original alphabet

The check box has side n+1. The number of outcomes per check is
the code cardinality times the number of local Walsh signs. The
exterior alphabet and the support of a single branch have different
cardinalities. The latter is the squared mass of the signed tensor.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Filter Topology Real

section Generic

variable {J : Type} [Fintype J] {A : J → Type} [∀ j, AddCommGroup (A j)]
variable [∀ j, Fintype (A j)] (B : AddSubgroup ((j : J) → A j)) (u : J → ℝ)
variable (P : ∀ j, Port (A j)) (hu : Function.Injective u) (m : ℕ)

variable {O Z : Type} [Fintype O] [Fintype Z] (g : Layout J O Z)

omit [∀ j, AddCommGroup (A j)] in
private theorem exterior_card :
    Nat.card (Boundary g A) = Nat.card ((j : J) → A j) ^ (Nat.card Z - Nat.card O) := by
  simp only [Nat.card_eq_fintype_card,card_boundary]

include P hu in
omit [Fintype O] [Fintype Z] in
private theorem signs_card : Nat.card (SignTable B u) = 2 ^ alphabetIndex B := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool,
    Nat.card_eq_fintype_card, card_digit_alphabet B u P hu]

omit [Fintype O] [Fintype Z] in
include hu in
private theorem words_card (h : Box J (m+1) → AddChar B ℂ) :
    Nat.card (external (lattice J m) B P h) = alphabetIndex B ^ excess J m := by
  rw [Nat.card_eq_fintype_card]
  exact lattice_card m B P u hu h

variable (σ : Z → Outcome B u) {height : Z → ℝ} (hg : Ordered g u height)

include hu hg in
private theorem lattice_prob (f : Frame g B → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑' y, ‖amplitude g B u P σ f y‖ ^ 2 =
      1 / (Nat.card (Z → Outcome B u) : ℝ) := by
  rw [tsum_fintype, Nat.card_eq_fintype_card, branch_probability g B u P σ hu hg f hf]

include hu hg in
private theorem lattice_mass :
    ∑' y, ‖signedOutput g B u P σ ℂ y‖ ^ 2 =
      (alphabetIndex B : ℝ) ^ (Nat.card Z - Nat.card O) := by
  rw [tsum_fintype, signedOutput_complex, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact raw_mass g B u P σ hu hg (fun _ => 1) (fun _ => norm_one)

end Generic

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))

theorem split_index : alphabetIndex (splitCode F C) = alphabetIndex C := by
  simp only [alphabetIndex,← Nat.card_eq_fintype_card,split_card,Nat.card_congr (flatten F).toEquiv]

theorem split_signs :
    Nat.card (SignTable (splitCode F C) (reference F)) = 2 ^ alphabetIndex C := by
  rw [signs_card (splitCode F C) (reference F) (ports F) (order_injective _), split_index]

theorem single_outcome :
    Nat.card (Outcome (splitCode F C) (reference F)) =
      Nat.card C * 2 ^ alphabetIndex C := by
  rw [Nat.card_prod, split_signs, Nat.card_eq_fintype_card (α := AddChar _ _),
    AddChar.card_eq, ← Nat.card_eq_fintype_card,split_card]

variable (n : ℕ)

theorem total_outcomes :
    Nat.card (Labels F C n) =
      (Nat.card C * 2 ^ alphabetIndex C) ^ ((n+1) ^ Fintype.card (Fine F)) := by
  rw [Nat.card_fun,single_outcome,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := Fine F)]

omit [∀ i, Fintype (G i)] in
theorem total_exterior :
    Nat.card (Exterior F n) = Nat.card ((i : I) → G i) ^ excess (Fine F) n := by
  rw [exterior_card (lattice (Fine F) n), Nat.card_congr (flatten F).toEquiv]
  simp only [Box, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Fine F), excess]

theorem support_size (h : Checks F C n) :
    Nat.card (external (lattice _ n) (splitCode F C) (ports F) h) =
      alphabetIndex C ^ excess (Fine F) n := by
  rw [words_card _ (reference F) (ports F) (order_injective _) n,split_index]

theorem outcome_probability (σ : Labels F C n)
    (f : Frame (lattice _ n) (splitCode F C) → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑' y, ‖amplitude (lattice _ n) (splitCode F C) (reference F) (ports F) σ f y‖ ^ 2 =
    1 / ((Nat.card C * 2 ^ alphabetIndex C : ℕ) : ℝ) ^ ((n+1) ^ Fintype.card (Fine F)) := by
  rw [← Nat.cast_pow,← total_outcomes F C n]
  exact lattice_prob (splitCode F C) (reference F) (ports F) (order_injective _)
    (lattice _ n) σ (lattice_ordered n _) f hf

theorem branch_mass (σ : Labels F C n) :
    ∑' y, ‖output F C n σ ℂ y‖ ^ 2 = (alphabetIndex C : ℝ) ^ excess (Fine F) n := by
  rw [← split_index F C]
  have he := lattice_mass (splitCode F C) (reference F) (ports F) (order_injective _)
    (lattice _ n) σ (lattice_ordered n _)
  simp only [Box,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α := Fine F)] at he
  exact he

omit [∀ i, Fintype (G i)] in
/-- The dimension charge of all exterior registers is negligible per
interior copy. This uses the full alphabet rather than the support size. -/
theorem charge_vanishes :
    Tendsto (fun n => log (Nat.card (Exterior F n)) / (n : ℝ) ^ Fintype.card (Fine F))
      atTop (𝓝 0) := by
  have he := (vanishing_boundary (Fine F)).mul_const (log (Nat.card ((i : I) → G i)))
  rw [zero_mul] at he
  refine he.congr fun n => ?_
  rw [total_exterior,Nat.cast_pow,log_pow]
  simp only [Box,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,div_mul_eq_mul_div]

end PhasePrices.Grid
