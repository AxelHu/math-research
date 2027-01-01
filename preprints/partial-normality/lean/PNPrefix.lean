import PNUniform

/-! # Mean square smallness after freezing a positive fraction of the digits -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

open MeasureTheory

theorem coarse_cells (p : Pair) {a e : ℝ} (ha : 0 < a) (ha' : 2*a ≤ 1)
    (he : 0 < e) :
    ∃ (δ : ℝ) (M : ℕ), 0 < δ ∧ ∀ (N d : ℕ), M ≤ N → (d:ℝ) ≤ δ*N →
    ∀ (P : Digits p.b a) (τ μ : Measure ℝ),
      IsProbabilityMeasure τ → IsProbabilityMeasure μ →
      translated p.b d (P.tail 0) τ μ →
      ∀ u : ℕ → ℂ, (∀ i, ‖u i‖ ≤ 1) →
      (∫ x, ‖weyl p.freq u N x‖^2 ∂μ) ≤ e*(N:ℝ)^2 := by
  obtain ⟨B,bound⟩ := uniform_weyl p ha ha' (show 0 < e/3 by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt ((B:ℝ)/(e/3))
  have bp := p.base_pos
  let δ := (e/3)/(2*p.b)
  have hd : 0 < δ := by
    unfold δ
    positivity
  refine ⟨δ,M,hd,?_⟩
  intro N d hN hdN P τ μ hτ hμ htrans u hu
  have nb : (B:ℝ)/(e/3) < N := hM.trans_le (by exact_mod_cast hN)
  have nb' := (div_lt_iff₀ (by positivity : 0 < e/3)).mp nb
  have nc : 2*(p.b:ℝ)*(d:ℝ) ≤ e/3*N := by
    have eq : 2*(p.b:ℝ)*δ = e/3 :=
      mul_div_cancel₀ _ (by positivity : 2*(p.b:ℝ) ≠ 0)
    simpa only [← mul_assoc,eq] using
      mul_le_mul_of_nonneg_left hdN (show 0 ≤ 2*(p.b:ℝ) by positivity)
  refine (bound N d P τ μ hτ hμ htrans u hu).trans ?_
  calc
    _ ≤ (N:ℝ)*(N*e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end Normality
