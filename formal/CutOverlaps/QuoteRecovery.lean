import CutOverlaps.SmoothedQuote
import CutOverlaps.QuoteChain

/-! A predictor reconstructed on a good set pays at most the
desired score there. On the complement the smoothing cost is
bounded independently of the desired conditional probabilities. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y R : Cells Ω} {B : Set Ω} {δ : ℝ}

theorem bit_order {u v : ℝ} (hu : 0 < u) (le : u ≤ v) : bits v ≤ bits u :=
  div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log hu le)) log_two_pos.le

omit [IsFiniteMeasure μ] in
theorem ask_le (hd : 0 < δ) (x : Ω) : ask μ X Y R B δ x ≤ bits δ :=
  bit_order hd (forecast_floor _ _)

theorem ask_exact (hd : 0 < δ)
    (recover : ∀ x ∈ B, B ∩ Y.atPoint x ⊆ R.atPoint x) :
    ∀ᵐ x ∂μ, x ∈ B → ask μ X Y R B δ x ≤ score μ univ X R x := by
  filter_upwards [Angles.live_ae μ (R.pair X),live_chance μ X R] with x live pos
  intro hx
  have nonempty : (B ∩ Y.atPoint x).Nonempty := ⟨x,hx,Y.mem x⟩
  rw [score_chance μ X R live,ask,forecast,if_pos nonempty,
    fraction_known μ R _ _ _ (recover x hx (sample_good hx))]
  exact bit_order pos (le_add_of_nonneg_right hd.le)

theorem ask_error (hd : 0 < δ)
    (recover : ∀ x ∈ B, B ∩ Y.atPoint x ⊆ R.atPoint x) :
    ∀ᵐ x ∂μ, ask μ X Y R B δ x ≤ score μ univ X R x + bits δ * bit Bᶜ x := by
  filter_upwards [ask_exact (μ := μ) (X := X) hd recover,score_nonnegative μ X R]
    with x exactCost nn
  by_cases good : x ∈ B
  · simpa [bit,good] using exactCost good
  rw [show bit Bᶜ x = 1 by simp [bit,good],mul_one]
  exact (ask_le hd x).trans (le_add_of_nonneg_left nn)

end CutOverlaps.Cells
