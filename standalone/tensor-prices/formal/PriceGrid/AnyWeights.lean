module

public import PriceGrid.Integral

/-!
# Nonzero coefficients on a boundary support

The directional integral lower bound survives arbitrary coefficient
changes preserving the support. Integrability of the actual cut rank
follows from the finiteness of the threshold profile, with both tails
zero. The field and the coefficients are otherwise unrestricted.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open MeasureTheory Real

variable {J O Z : Type} [Fintype Z]

theorem threshold_integrable (u : Z → ℝ) (f : (Z → Prop) → ℝ)
    (h₁ : f (fun _ => True) = 0) (h₀ : f (fun _ => False) = 0) :
    Integrable (fun t : ℝ => f (fun i => t < u i)) := by
  obtain ⟨a,ha⟩ := Finite.bddBelow_range u
  obtain ⟨b,hb⟩ := Finite.bddAbove_range u
  obtain ⟨d,hd⟩ := Finite.bddAbove_range (fun p => ‖f p‖)
  have hm : Measurable (fun t : ℝ => fun i => t < u i) :=
    Measurable.of_eval fun _ => measurableSet_setOfPred.mp
      (measurableSet_lt measurable_id measurable_const)
  have hi : Integrable ((Set.Icc a b).indicator (fun _ => d)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  refine hi.mono' ((measurable_of_finite f).comp hm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ Set.Icc a b
  · rw [Set.indicator_of_mem ht]
    exact hd ⟨_,rfl⟩
  rw [Set.indicator_of_notMem ht]
  by_cases h : t < a
  · have he : (fun i => t < u i) = (fun _ => True) :=
      funext fun i => propext (iff_true_intro (h.trans_le (ha ⟨i,rfl⟩)))
    simp [he,h₁]
  · have ht' : b < t := lt_of_not_ge fun e => ht ⟨le_of_not_gt h,e⟩
    have he : (fun i => t < u i) = (fun _ => False) :=
      funext fun i => propext (iff_false_intro (ht'.not_ge ∘
        fun e : t < u i => e.le.trans (hb ⟨i,rfl⟩)))
    simp [he,h₀]

private theorem log_zero_of_small {n : ℕ} (h : n ≤ 1) : Real.log (n : ℝ) = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h <;> simp [h]

theorem rank_cost_all {K : Type} [Field K] [Fintype J] {A : J → Type}
    [∀ j, Fintype (A j)] (g : Layout J O Z) (f : Boundary g A → K) :
    Real.log (flattening g (fun _ => True) f).rank = 0 := by
  apply log_zero_of_small
  refine Matrix.rank_le_card_height _ |>.trans (Fintype.card_le_one_iff.mpr ?_)
  intro x y
  funext j z
  exact (z.property trivial).elim

theorem rank_cost_empty {K : Type} [Field K] [Fintype J] {A : J → Type}
    [∀ j, Fintype (A j)] (g : Layout J O Z) (f : Boundary g A → K) :
    Real.log (flattening g (fun _ => False) f).rank = 0 := by
  apply log_zero_of_small
  refine Matrix.rank_le_card_width _ |>.trans (Fintype.card_le_one_iff.mpr ?_)
  intro x y
  funext j z
  exact z.property.elim

theorem log_rank_integrable {K : Type} [Field K] [Fintype J] {A : J → Type}
    [∀ j, Fintype (A j)] (g : Layout J O Z) (u : Z → ℝ) (f : Boundary g A → K) :
    Integrable (fun t : ℝ => Real.log (flattening g (fun z => t < u z) f).rank) := by
  apply threshold_integrable u (fun s => Real.log (flattening g s f).rank)
  · exact rank_cost_all g f
  · exact rank_cost_empty g f

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))
variable (n : ℕ) (w : I → ℝ) (h : Checks F C n) {K : Type} [Field K]

theorem integral_grid_lower (f : Exterior F n → K)
    (hf : Supported (lattice _ n) (splitCode F C) (ports F) h f) :
    (n : ℝ) ^ Fintype.card (Fine F) * (directionMoment C w + directionMoment C (-w)) ≤
      ∫ t, Real.log (flattening (lattice _ n) (above F n w t) f).rank := by
  let σ : Labels F C n := fun z => (h z,fun _ => false)
  rw [← integral_outputProfile F C n w σ K]
  refine integral_mono (outputProfile_integrable F C n w σ K)
    (log_rank_integrable _ (level (n+1) (lifted F w)) f) ?_
  intro t
  rw [outputProfile, grid_rank]
  exact Real.log_le_log (Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => original_rank_pos _ _ _))
    (Nat.cast_le.mpr (grid_rank_lower F C n w t h f hf))

end PhasePrices.Grid
