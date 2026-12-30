module

public import OrderedFibers.Loss

@[expose] public section

/-!
# Uniform powers without injectivity of the readout tuple
-/

noncomputable section
namespace OrderedPhases.Power.Fibers

variable {X J D I : Type} [Fintype X] [Fintype J]
  (V : X → Word X) (T : X → ℕ) (τ N : ℝ)

def exponent := 1 / (1 + slope N * totalCost V T τ)

theorem exponent_pos (ht : 0 < τ) : 0 < exponent V T τ N :=
  one_div_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (slope_nonneg _) (cost_nonnegative V T τ ht)))

theorem exponent_le (ht : 0 < τ) : exponent V T τ N ≤ 1 := by
  have h := mul_nonneg (slope_nonneg N) (cost_nonnegative V T τ ht)
  rw [exponent, div_le_iff₀ (by linarith)]
  linarith

variable [DecidableEq J] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  (L : J → X → D) (μ : I → Law X) (q : I → X → Circle)

theorem upper (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) (hv : Repairs L V)
    (hg : ∀ x, Glues L (V x) (T x))
    (hr : ∀ i, mass L (μ i) (q i) ≤ N * value L (μ i) (q i)) :
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^ exponent V T τ N := by
  by_cases hb : 0 < joint L μ q
  · obtain ⟨hp, hl⟩ := joint_loss L μ q V T τ N ht hm hv hg hr hb
    have hθ := Real.rpow_pos_of_pos hp (exponent V T τ N)
    have he := mul_le_mul_of_nonneg_left hl (exponent_pos V T τ N ht).le
    have hd : 0 < 1 + slope N * totalCost V T τ :=
      add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg (slope_nonneg _) (cost_nonnegative V T τ ht))
    rw [← mul_assoc, show exponent V T τ N * (1+slope N*totalCost V T τ) = 1 by
      rw [exponent, div_mul_cancel₀ _ hd.ne'], one_mul] at he
    rw [← Real.log_le_log_iff hb hθ, Real.log_rpow hp]
    rw [loss, loss, mul_neg, neg_le_neg_iff] at he
    exact he
  exact (le_of_not_gt hb).trans (Real.rpow_nonneg
    (Finset.prod_nonneg (fun _ _ => value_nonneg _ _ _)) _)

theorem bounds (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) (hv : Repairs L V)
    (hg : ∀ x, Glues L (V x) (T x)) :
    (∏ i, value L (μ i) (q i)) ≤ joint L μ q ∧
    joint L μ q ≤ (∏ i, value L (μ i) (q i)) ^
      exponent V T τ (Finset.univ.image (key L)).card :=
  ⟨lower _ _ _, upper V T τ _ L μ q ht hm hv hg (fun _ => number_bound _ _ _)⟩

omit [DecidableEq J] in
theorem uniform_of_repairs (ht : 0 < τ) (hv : Repairs L V)
    (hg : ∀ x, Glues L (V x) (T x)) : Uniform L τ := by
  classical
  let N : ℝ := (Finset.univ.image (key L)).card
  refine ⟨exponent V T τ N, exponent_pos V T τ N ht, exponent_le V T τ N ht, ?_⟩
  intro K _ _ ν Z hm
  exact bounds V T τ L ν Z ht hm hv hg

omit [DecidableEq J] in
theorem uniform_of_lifts [DecidableEq X] (hl : Lifts L) (ht : 0 < τ) : Uniform L τ := by
  classical
  obtain ⟨W, hw⟩ := repair_words L hl
  exact uniform_of_repairs W (fun x => Stack.budget (W x).length) τ L ht hw
    (fun x => budgeted (hw.1 x))

end OrderedPhases.Power.Fibers
