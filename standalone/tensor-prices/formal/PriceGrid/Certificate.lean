module

public import PriceGrid.Averages
public import PriceGrid.Dual
public import PriceGrid.Identity
public import PriceGrid.Rates
public import PriceGrid.Transfer

/-!
# Simultaneous grid certificate

The labels refer to a single fixed instrument chosen before all scalar
coordinates and thresholds. This theorem bundles the consequences used
for each outcome. The universal entry point takes only the code and the
side length, with no choices of subgroups or decoding maps as hypotheses.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real MeasureTheory

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))
variable (n : ℕ)

def support (σ : Labels F C n) :=
  external (lattice _ n) (splitCode F C) (ports F) (fun z => (σ z).1)

abbrev Inputs := Frame (lattice (Fine F) n) (splitCode F C)

/-- All statements here concern the same choice of alphabet splitting
and local instrument. The physical projection w and its ties can change
between observations. -/
structure Certificate : Prop where
  cardinal : Nat.card (Labels F C n) =
    (Nat.card C * 2 ^ alphabetIndex C) ^ ((n+1) ^ Fintype.card (Fine F))
  probability : ∀ (σ : Labels F C n) (f : Inputs F C n → ℂ), (∀ x, ‖f x‖ = 1) →
    ∑' y, ‖amplitude (lattice _ n) (splitCode F C) (reference F) (ports F) σ f y‖ ^ 2 =
      1 / ((Nat.card C * 2 ^ alphabetIndex C : ℕ) : ℝ) ^ ((n+1) ^ Fintype.card (Fine F))
  words : ∀ σ, Nat.card (support F C n σ) = alphabetIndex C ^ excess (Fine F) n
  mass : ∀ σ, ∑' y, ‖output F C n σ ℂ y‖ ^ 2 = (alphabetIndex C : ℝ) ^ excess (Fine F) n
  nonzero : ∀ (σ : Labels F C n) (K : Type) [Field K] (y : Exterior F n),
    output F C n σ K y ≠ 0 ↔ y ∈ support F C n σ
  solve : ∀ (h : Checks F C n) (w : I → ℝ)
      (d : Boundary (lattice _ n) (Digit (splitCode F C) (order (lifted F w)))),
    ∃! x : Inputs F C n, checks (lattice _ n) (splitCode F C) (ports F) x = h ∧
      boundaryDigits (lattice _ n) (splitCode F C) (order (lifted F w)) x.2 = d ∧
      sweep (lattice _ n) (splitCode F C) (order (lifted F w))
        (level (n+1) (order (lifted F w))) (ports F) (order_injective _) h d =
      readRow (lattice _ n) (splitCode F C) x
  digits : ∀ (σ : Labels F C n) (w : I → ℝ),
    Function.Bijective (fun y : support F C n σ =>
      boundaryDigits (lattice _ n) (splitCode F C) (order (lifted F w)) y.val)
  rank : ∀ (σ : Labels F C n) (K : Type) [Field K] (w : I → ℝ) (t : ℝ),
    (flattening (lattice _ n) (above F n w t) (output F C n σ K)).rank =
      ∏ o : Box (Fine F) n, (original C (translatedCut F n w t o) K).rank
  flat : ∀ (σ : Labels F C n) (w : I → ℝ) (t : ℝ),
    Flat (flattening (lattice _ n) (above F n w t) (output F C n σ ℂ))
      (alphabetIndex C ^ excess (Fine F) n)
  integral : ∀ (σ : Labels F C n) (K : Type) [Field K] (w : I → ℝ),
    (∫ t, outputProfile F C n w σ K t) =
    (n : ℝ) ^ Fintype.card (Fine F) * ∫ t, Real.log (original C (fun i => t < w i) K).rank

theorem certificate : Certificate F C n where
  cardinal := total_outcomes F C n
  probability := outcome_probability F C n
  words σ := support_size F C n (fun z => (σ z).1)
  mass := branch_mass F C n
  nonzero σ K _ y :=
    signedOutput_supported _ (splitCode F C) (reference F) (reference F)
      (ports F) σ (order_injective _) (lattice_ordered n _) K y
  solve h w d := sweep_correct _ _ _ _ (ports F) (order_injective (lifted F w)) h d
    (lattice_ordered n _)
  digits σ w := lattice_digits n (splitCode F C) (ports F)
    (fun z => (σ z).1) _ (order_injective (lifted F w))
  rank σ K _ w t := grid_rank F C n w t σ K
  flat σ w t := grid_flat F C n w t σ
  integral σ K _ w := directional_identity F C n w σ K

theorem abelian_grid : Certificate (decompose G) C n := certificate _ C n

end PhasePrices.Grid
