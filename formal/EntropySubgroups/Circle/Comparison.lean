import EntropySubgroups.Circle.Baseline
import EntropySubgroups.Circle.Bounds
import EntropySubgroups.Window.Cutoff
import EntropySubgroups.Window.Pack

/-!
# Turning one suitable character into a family inequality

All the blocks are compared on the same finite interval. The length of
each resolution window can vary independently above its entropy deficit.
-/

noncomputable section
open Finset Real EntropyIncrements EntropyIncrements.Gauss

namespace EntropySubgroups.Circle

variable {B : Type*} [Fintype B] {lam : B → ℝ}

theorem area_sum (θ : B → ℝ) (g : B → Curve) (F : Curve)
    (hg : ∀ t, (∑ j, θ j * g j t) ≤ F t) {R : ℝ} (hr : 0 ≤ R) :
    (∑ j, θ j * area 0 R (g j)) ≤ area 0 R F := by
  let U : Curve := ∑ j, θ j • g j
  have h₀ : ∀ t, U t ≤ F t := by
    intro t
    simpa only [U, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul] using hg t
  have ha := area_mono (u := U) hr fun t _ => h₀ t
  simpa only [U, map_sum, map_smul, smul_eq_mul] using ha

theorem weighted_area (P : Allocation lam) {L R K : ℝ} (hl : 0 ≤ L)
    (hr : L ≤ R) (hk : 0 ≤ K) (D : B → ℝ) (hd : ∀ j, D j ≤ P.h j)
    (F : Curve) (f g : B → Curve)
    (hc : ∀ j, Window.Covers (P.h j) (f j) (g j))
    (hf : ∀ j t, f j t ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ t, (∑ j, P.θ j * g j t) ≤ F t)
    (hb : ∀ j, area 0 L (f j) ≤ 2*K+3+3 ∧ L-2*K-4-D j ≤ area L R (f j) ∧
      area 0 R F - area 0 R (f j) ≤ D j) :
    (∑ j, P.θ j * (P.h j * (1 - 2 * exp (2*K+4-L/4) * exp (P.h j)))) ≤
      ∑ j, P.θ j * D j := by
  have hi (j : B) :
      P.θ j * (P.h j * (1 - 2 * exp (2*K+4-L/4) * exp (P.h j))) ≤
        P.θ j * D j + (P.θ j * area 0 R (g j) - P.θ j * area 0 R F) := by
    obtain ⟨h₀, h₁, h₂⟩ := hb j
    have ha := Window.cutoff_input (P.length j) hl hr (hf j) (hc j)
    have he : 1 - 2 * exp (2*K+4-L/4) * exp (P.h j) ≤
        1 - exp (-area L R (f j)) - exp (-L/4 + P.h j + area 0 L (f j)/2) := by
      rw [mul_assoc, ← exp_add]
      have h₃ : exp (-area L R (f j)) ≤ exp (2*K+4-L/4+P.h j) :=
        exp_le_exp.mpr (by linarith only [h₁, hd j, hl])
      have h₄ : exp (-L/4+P.h j+area 0 L (f j)/2) ≤ exp (2*K+4-L/4+P.h j) :=
        exp_le_exp.mpr (by linarith only [h₀, hk])
      linarith only [h₃, h₄]
    rw [← mul_sub, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (P.pos j)
    linarith only [ha, h₂, mul_le_mul_of_nonneg_left he (P.length j)]
  have hs := sum_le_sum (s := univ) fun j _ => hi j
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, P.total, one_mul] at hs
  linarith only [hs, area_sum P.θ g F hg (hl.trans hr)]

variable {I G : Type*} [Fintype I] [DecidableEq I] {Ω : I → Type*}
  [∀ i, Fintype (Ω i)] {w : ∀ i, Ω i → ℝ} [AddCommGroup G]

open Heat Filter

theorem character_packing [DecidableEq G] (hw : ∀ i x, 0 < w i x)
    (hs : ∀ i, ∑ x, w i x = 1) (X : ∀ i, Ω i → G) (block : B → Finset I)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    (htotal : 1 ≤ ∑ j, lam j) {L : ℝ} (hL : 0 ≤ L) (χ : G →+ Torus)
    (A : Finset G) (hsig : L ≤ discreteEntropy (weight w) (χ ∘ Cover.Y X))
    (ha : ∀ a ∈ A, ∀ b ∈ A, ‖χ (a-b)‖ ≤ exp (-L))
    (hA : 1/2 ≤ ∑ i, if Cover.Y X i ∈ A then weight w i else 0) :
    (∑ j, lam j * exp (-(2 * Cover.D w X (block j)))) ≤
      1 + 6 * exp (2 * doubling (weight w) (Cover.Y X) + 4 - L / 4) *
        ((∑ j, lam j) - 1) := by
  let U := lifted X χ
  let Y := Cover.Y X
  let K := doubling (weight w) Y
  let D : B → ℝ := fun j => Cover.D w X (block j)
  let E := 2 * exp (2*K+4-L/4)
  have hw' := weight_pos hw
  have hs' := weight_sum hs
  have hk : 0 ≤ K := gain_nonneg _ _ _ _ hw' hs' hw' hs'
  have hu (a : ∀ i, Ω i) : (blockSum U univ a : Torus) = χ (Y a) :=
    lifted_block X χ univ a
  have h₀ := coarse _ Y hw' hs' _ χ hu L A ha hA
  have hh := saturation (weight w) _ hw' hs' (χ ∘ Y) hu zero_lt_one
  obtain ⟨R, hr, hx⟩ := ((eventually_ge_atTop L).and hh).exists
  have h₁ : L-1 ≤ h (weight w) (blockSum U univ) R - noiseH R :=
    (sub_le_sub_right hsig _).trans hx
  have hb := block_areas baseline_bound hw hs X χ hL h₀ h₁ hr
  have he : 3 * E = 6 * exp (2*K+4-L/4) := by unfold E; ring
  change _ ≤ 1 + 6 * exp (2*K+4-L/4) * _
  rw [← he]
  refine Window.packing (D := D) hlam (fun j => Cover.D_nonneg hw hs X (block j))
    htotal (show 0 ≤ E by unfold E; positivity) ?_
  intro P hp
  obtain ⟨g, _, hc, hg⟩ := window_comparison hw hs U block lam hlam hpack P
  exact weighted_area P hL hr hk D hp (blockProfile hw hs U univ)
    (fun j => blockProfile hw hs U (block j)) g hc
    (fun j => blockProfile_unit hw hs U (block j)) hg (fun j => hb (block j))

end EntropySubgroups.Circle
