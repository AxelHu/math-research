import CircleLists.Integral.Comparison

/-! Product phases on finite cycles. Edge orientations are represented
by signed phase lengths and conjugated amplitudes, so vertices need not
be independent. -/

open MeasureTheory Finset
noncomputable section
namespace CircleLists.Integral

variable {J X : Type*}

theorem wave_add (s x y : ℝ) : wave s (x + y) = wave s x * wave s y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem product_wave (I : Finset J) (d : J → ℝ) (s : ℝ) :
    ∏ i ∈ I, wave s (d i) = wave s (∑ i ∈ I, d i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [wave]
  | @insert i I h ih =>
    rw [prod_insert h, sum_insert h, ih, wave_add]

variable [Fintype J] [MeasurableSpace X]

def edgeTrace (μ : Measure X) (A : J → X → ℂ) (D : J → X → ℝ) (s : ℝ) :=
  ∫ x, (∏ i, A i x * wave s (D i x)) ∂μ

theorem edge_cycle (μ : Measure X) (A : J → X → ℂ) (D : J → X → ℝ) (s : ℝ) :
    edgeTrace μ A D s = cycle μ (fun x => ∏ i, A i x) (fun x => ∑ i, D i x) s := by
  unfold edgeTrace cycle
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.prod_mul_distrib, product_wave]

variable {μ : Measure X} [SFinite μ]
  {A : J → X → ℂ} {B D : J → X → ℝ}

theorem erase_masks
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i))
    (hi : Integrable (fun x => ∏ i, B i x) μ)
    (hD : ∀ i, Measurable (D i)) (hle : ∀ i, ∀ᵐ x ∂μ, ‖A i x‖ ≤ B i x)
    (u H : ℝ) :
    ‖∫ t : ℝ, (bell t : ℂ) * edgeTrace μ A D (u + H * t)‖ ≤
      (∫ t : ℝ, (bell t : ℂ) * edgeTrace μ (fun i x => (B i x : ℂ)) D (H * t)).re := by
  have ha : Measurable (fun x => ∏ i, A i x) := by fun_prop
  have hb : Measurable (fun x => ∏ i, B i x) := by fun_prop
  have hd : Measurable (fun x => ∑ i, D i x) := by fun_prop
  have h : ∀ᵐ x ∂μ, ‖∏ i, A i x‖ ≤ ∏ i, B i x := by
    filter_upwards [ae_all_iff.mpr hle] with x hx
    rw [norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hx i)
  have g := gaussian_comparison ha hb hi hd h u H
  unfold averageCycle at g
  simpa only [edge_cycle, Complex.ofReal_prod, zero_add] using g

end CircleLists.Integral
