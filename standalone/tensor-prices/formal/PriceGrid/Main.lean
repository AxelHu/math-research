module

public import PriceGrid.Orders
public import PriceGrid.Original
public import PriceGrid.Outputs

/-!
# The grid theorem for arbitrary finite abelian codes

Choose any primary coordinates at each site. A single fixed local
instrument works for every scalar placement and every threshold. Its
unnormalized branches have exactly the product of the original cut
ranks, over any field, even with tied physical positions. This also
bounds the ranks from below for arbitrary nonzero replacements of the
coefficients on the same external support.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))

/-- One arbitrary but fixed numbering of each character fiber. -/
def reference := order (fun _ : Fine F => (0 : ℝ))

abbrev Labels (n : ℕ) :=
  Box (Fine F) (n+1) → Outcome (splitCode F C) (reference F)

abbrev Checks (n : ℕ) := Box (Fine F) (n+1) → AddChar (splitCode F C) ℂ

variable (n : ℕ) (w : I → ℝ) (t : ℝ)

def above (z : Box (Fine F) (n+1)) : Prop := t < level (n+1) (lifted F w) z

def translatedCut (o : Box (Fine F) n) (i : I) : Prop :=
  t < level n (lifted F w) o + w i

omit [∀ i, Fintype (G i)] in
theorem above_high : High (lattice (Fine F) n) (above F n w t) (order (lifted F w)) := by
  intro o i j hi hij
  unfold above at hi ⊢
  rw [level_shift] at hi ⊢
  exact hi.trans_le (add_le_add_right (order_refines _ hij) _)

abbrev Exterior := Boundary (lattice (Fine F) n) (Letter F)

def output (σ : Labels F C n) (K : Type) [Field K] : Exterior F n → K :=
  signedOutput (lattice (Fine F) n) (splitCode F C) (reference F) (ports F) σ K

abbrev GridClasses (h : Checks F C n) :=
  Classes (lattice (Fine F) n) (above F n w t) (splitCode F C) (ports F) h

theorem grid_classes (h : Checks F C n) (K : Type) [Field K] :
    Nat.card (GridClasses F C n w t h) =
    ∏ o : Box (Fine F) n, (original C (translatedCut F n w t o) K).rank := by
  let u := order (lifted F w)
  have hs := above_high F n w t
  have hu : Function.Injective u := order_injective _
  have hh := classes_card _ _ _ _ (ports F) h hu (lattice_ordered n u) hs
  have hp : 0 < Nat.card (GridClasses F C n w t h) := by
    apply Nat.pos_of_mul_pos_right (b :=
      Nat.card (Slice (lattice (Fine F) n) (above F n w t) (Digit (splitCode F C) (-u))))
    rw [hh]
    exact Nat.card_pos
  have hq (o) : 0 < (original C (translatedCut F n w t o) K).rank := original_rank_pos _ _ _
  refine Nat.cast_injective (R := ℝ) (Real.log_injOn_pos
    (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (Finset.prod_pos fun o _ => hq o)) ?_)
  rw [Nat.cast_prod, Real.log_prod (fun o _ => Nat.cast_ne_zero.mpr (hq o).ne'),
    classes_log _ _ _ _ (ports F) h hu (lattice_ordered n u) hs]
  apply Finset.sum_congr rfl
  intro o _
  rw [original_log_rank]
  simp only [above,level_shift]
  exact cut_split F C (translatedCut F n w t o)

theorem grid_rank_lower (h : Checks F C n) {K : Type} [Field K]
    (f : Exterior F n → K)
    (hf : Supported (lattice _ n) (splitCode F C) (ports F) h f) :
    (∏ o : Box (Fine F) n, (original C (translatedCut F n w t o) K).rank) ≤
      (flattening (lattice _ n) (above F n w t) f).rank := by
  rw [← grid_classes F C n w t h K]
  exact (solution_rectangles _ _ _ _ (ports F) h (order_injective _)
    (lattice_ordered n _) (above_high F n w t)).rank_lower _
      (support_matrix _ _ _ (ports F) h f hf)

/-- Exact product identity for the integer signed branch in any field. -/
theorem grid_rank (σ : Labels F C n) (K : Type) [Field K] :
    (flattening (lattice _ n) (above F n w t) (output F C n σ K)).rank =
      ∏ o : Box (Fine F) n, (original C (translatedCut F n w t o) K).rank := by
  let u := order (lifted F w)
  have hu : Function.Injective u := order_injective _
  have hg := lattice_ordered n u
  rw [← grid_classes F C n w t (fun z => (σ z).1) K]
  exact rank_product_card _ _ _ u (ports F) _ hu hg (above_high F n w t) _
    (signedOutput_supported _ _ _ _ (ports F) σ hu hg K)
    (signedWeight _ _ (ports F) σ K) (signedOutput_value _ _ _ _ (ports F) σ hu hg K)

/-- There are no auxiliary decomposition, instrument, or order hypotheses
in this specialization. -/
theorem abelian_grid_rank (σ : Labels (decompose G) C n) (K : Type) [Field K] :
    (flattening (lattice _ n) (above (decompose G) n w t)
      (output (decompose G) C n σ K)).rank =
    ∏ o : Box (Fine (decompose G)) n,
      (original C (translatedCut (decompose G) n w t o) K).rank :=
  grid_rank _ C n w t σ K

end PhasePrices.Grid
