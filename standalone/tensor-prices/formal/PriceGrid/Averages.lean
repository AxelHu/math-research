module

public import PriceGrid.AnyWeights
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging the threshold integral

The joint law of the scalar coordinates can be arbitrary. Finite first
moments suffice for the integral lower bound. Equality for the signed
outputs holds pointwise before averaging. In particular no exceptional
set of directions has to be removed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open MeasureTheory Real
open scoped Classical

variable {Z X : Type} [Fintype Z] [MeasurableSpace X] (μ : Measure X)

private theorem threshold_norm_bound (u : Z → ℝ) (f : (Z → Prop) → ℝ)
    (h₁ : f (fun _ => True) = 0) (h₀ : f (fun _ => False) = 0)
    {d : ℝ} (hd : ∀ s, ‖f s‖ ≤ d) :
    ‖∫ t : ℝ, f (fun i => t < u i)‖ ≤ ((∑ i, |u i|) + ∑ i, |u i|) * d := by
  let b := ∑ i, |u i|
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hi (i : Z) : |u i| ≤ b := Finset.single_le_sum
    (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have ht : Integrable ((Set.Icc (-b) b).indicator (fun _ => d)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hm : (fun t : ℝ => ‖f (fun i => t < u i)‖) ≤
      (Set.Icc (-b) b).indicator (fun _ => d) := by
    intro t
    by_cases he : t ∈ Set.Icc (-b) b
    · rw [Set.indicator_of_mem he]
      exact hd _
    rw [Set.indicator_of_notMem he]
    by_cases h : t < -b
    · have hu : (fun i => t < u i) = (fun _ => True) :=
        funext fun i => propext (iff_true_intro
          (h.trans_le (neg_le.mp ((neg_le_abs _).trans (hi i)))))
      simp [hu,h₁]
    · have ht' : b < t := lt_of_not_ge fun e => he ⟨le_of_not_gt h,e⟩
      have hu : (fun i => t < u i) = (fun _ => False) :=
        funext fun i => propext (iff_false_intro
          (((le_abs_self _).trans (hi i)).trans_lt ht').not_gt)
      simp [hu,h₀]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono (threshold_integrable u f h₁ h₀).norm ht hm).trans ?_)
  rw [integral_indicator_const d measurableSet_Icc, volume_real_Icc, sub_neg_eq_add,
    max_eq_left (add_nonneg hb hb), smul_eq_mul]

theorem threshold_average_integrable (u : X → Z → ℝ) (f : (Z → Prop) → ℝ)
    (h₁ : f (fun _ => True) = 0) (h₀ : f (fun _ => False) = 0)
    (hm : ∀ i, Measurable (fun x => u x i)) (hi : ∀ i, Integrable (fun x => u x i) μ) :
    Integrable (fun x => ∫ t : ℝ, f (fun i => t < u x i)) μ := by
  obtain ⟨d,hd⟩ := Finite.bddAbove_range (fun p => ‖f p‖)
  have ht : Measurable (fun q : X × ℝ => fun i => q.2 < u q.1 i) :=
    Measurable.of_eval fun i => measurableSet_setOfPred.mp
      (measurableSet_lt measurable_snd ((hm i).comp measurable_fst))
  have hj : StronglyMeasurable (Function.uncurry
      (fun (x : X) (t : ℝ) => f (fun i => t < u x i))) :=
    ((measurable_of_finite f).comp ht).stronglyMeasurable
  have hb : Integrable (fun x => ∑ i, |u x i|) μ :=
    integrable_finsetSum _ fun i _ => (hi i).abs
  refine ((hb.add hb).mul_const d).mono' hj.integral_prod_right.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  exact threshold_norm_bound _ f h₁ h₀ (fun p => hd ⟨p,rfl⟩)


variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))
variable (n : ℕ) (v : X → I → ℝ) {K : Type} [Field K]

/-- The original code cost integrated over each threshold and then
against the specified law of scalar coordinates. -/
def averageCut := ∫ x, (∫ t, profile C (v x) t) ∂μ

def averageBoundary (f : Exterior F n → K) :=
  ∫ x, (∫ t, Real.log (flattening (lattice _ n) (above F n (v x) t) f).rank) ∂μ

theorem cut_extreme :
    cut C (fun _ => True) = 0 ∧ cut C (fun _ => False) = 0 := by
  let F := decompose G
  let u := reference F
  have hu : Function.Injective u := order_injective _
  have he : cut C (fun _ => False) = 0 := by
    rw [← cut_split F C, cut_eq _ u (ports F) hu _ (fun _ _ h _ => h)]
    simp
  refine ⟨?_,he⟩
  rw [← he]
  rw [cut,cut,show (fun _ : I => ¬True) = (fun _ => False) from funext fun _ => not_true_eq_false,
    show (fun _ : I => ¬False) = (fun _ => True) from funext fun _ => not_false_eq_true, add_comm]

variable (hm : ∀ i, Measurable (fun x => v x i))
variable (hi : ∀ i, Integrable (fun x => v x i) μ)

include hm hi in
theorem averageCut_integrable :
    Integrable (fun x => ∫ t, profile C (v x) t) μ :=
  threshold_average_integrable μ v (cut C) (cut_extreme C).1 (cut_extreme C).2 hm hi

omit [∀ i, Fintype (G i)] in
include hm hi in
theorem averageBoundary_integrable (f : Exterior F n → K) :
    Integrable (fun x => ∫ t, Real.log
      (flattening (lattice _ n) (above F n (v x) t) f).rank) μ := by
  let u := fun x z => level (n+1) (lifted F (v x)) z
  have hmm (z) : Measurable (fun x => u x z) :=
    Finset.measurable_sum _ fun j _ => (hm j.1).const_mul _
  have hii (z) : Integrable (fun x => u x z) μ :=
    integrable_finsetSum _ fun j _ => (hi j.1).const_mul _
  exact threshold_average_integrable μ u (fun s => Real.log
    (flattening (lattice _ n) s f).rank) (rank_cost_all _ f) (rank_cost_empty _ f) hmm hii

include hm hi in
theorem average_grid_lower (h : Checks F C n) (f : Exterior F n → K)
    (hf : Supported (lattice _ n) (splitCode F C) (ports F) h f) :
    (n : ℝ) ^ Fintype.card (Fine F) * averageCut μ C v ≤ averageBoundary μ F n v f := by
  rw [averageCut, ← integral_const_mul]
  refine integral_mono ((averageCut_integrable μ C v hm hi).const_mul _)
    (averageBoundary_integrable μ F n v hm hi f) ?_
  intro x
  dsimp only
  rw [integral_profile]
  exact integral_grid_lower F C n (v x) h f hf

/-- Pointwise identity gives equality under the integral. The two preceding
integrability lemmas verify finiteness for measurable first-moment data. -/
theorem average_grid_eq (σ : Labels F C n) (K : Type) [Field K] :
    averageBoundary μ F n v (output F C n σ K) =
      (n : ℝ) ^ Fintype.card (Fine F) * averageCut μ C v := by
  have he : (fun x => ∫ t, outputProfile F C n (v x) σ K t) =
      (fun x => (n : ℝ) ^ Fintype.card (Fine F) * ∫ t, profile C (v x) t) := by
    funext x
    rw [integral_profile,integral_outputProfile]
  change (∫ x, (∫ t, outputProfile F C n (v x) σ K t) ∂μ) = _
  rw [he,integral_const_mul,averageCut]
end PhasePrices.Grid
