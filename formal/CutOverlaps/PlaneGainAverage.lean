import CutOverlaps.PlaneGainFitting
import CutOverlaps.GroupGainWeights

/-! Average the two coupled gains first with a fair selector and
then retain the common part of the probabilities under any strictly
positive selector. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells

universe u
variable {X B : Type u} {A : Type*}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
  (μ : Measure X) [IsProbabilityMeasure μ] (P : Measure A) [IsProbabilityMeasure P]
  (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}

theorem average (Z : A → Bool → B → ℂ)
    (inc : ∀ a, PlaneIncrement Q L δ c (pairDelta Z a))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (e : Code) (x : X → ℤ × ℤ)
    (good : ∀ a, Fits e (difference x) L (pairDelta Z a)) :
    let u := fun t => e (x t)
    let r := column (vectorEntry L Z) e
    c/2 * ((2-δ)*L - GroupGain.cost (μ.prod μ) (GroupGain.gap u u)) ≤
      2 * ((∫ s, GroupGain.joined μ Q u (r s) ∂(P.prod coin)) - GroupGain.cost μ u) + 2 := by
  let u := fun t => e (x t)
  let r := column (vectorEntry L Z) e
  let J (a : A) (i : Bool) := GroupGain.joined μ Q u (r (a,i))
  have h (a : A) : c/2 * ((2-δ)*L - GroupGain.cost (μ.prod μ) (GroupGain.gap u u)) ≤
      2 * ((∫ i, J a i ∂coin) - GroupGain.cost μ u) + 2 := by
    have b := projected_step μ Q (L := L) (δ := δ) (c := c)
      (a := Z a false) (b := Z a true) (inc a) hd hc e x (good a)
    convert b using 1
    rw [coin_mean]
    change 2 * ((J a false + J a true) / 2 - GroupGain.cost μ u) + 2 =
      (J a false - GroupGain.cost μ u) + (J a true - GroupGain.cost μ u) + 2
    ring
  have h' := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite h
  change _ ≤ 2 * ((∫ s, GroupGain.joined μ Q u (r s) ∂(P.prod coin)) - GroupGain.cost μ u) + 2
  rw [integral_prod _ Integrable.of_finite]
  simpa only [integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite,integral_const,
    probReal_univ,one_smul,integral_const_mul] using h'

private theorem weighted {a b c d t : ℝ} (pa : 0 < a) (la : a ≤ 1)
    (h : c*t ≤ 2*b+2) (h' : a*b ≤ d) : a*c*t ≤ 2*d+2 := by
  linarith only [la,mul_le_mul_of_nonneg_left h pa.le,h']

theorem biased (τ : Measure Bool) [IsProbabilityMeasure τ]
    (pos : ∀ i, 0 < τ.real {i}) (Z : A → Bool → B → ℂ)
    (inc : ∀ a, PlaneIncrement Q L δ c (pairDelta Z a))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (e : Code) (x : X → ℤ × ℤ)
    (good : ∀ a, Fits e (difference x) L (pairDelta Z a)) :
    let u := fun t => e (x t)
    let r := column (vectorEntry L Z) e
    (reserve τ * (c/2)) * ((2-δ)*L - GroupGain.cost (μ.prod μ) (GroupGain.gap u u)) ≤
      2 * ((∫ s, GroupGain.joined μ Q u (r s) ∂(P.prod τ)) - GroupGain.cost μ u) + 2 :=
  weighted (reserve_pos τ pos) (reserve_le τ)
    (average μ P Q (L := L) (δ := δ) (c := c) Z inc hd hc e x good)
    (average_selector τ P (fun s => GroupGain.joined μ Q (fun t => e (x t))
      (column (vectorEntry L Z) e s)) (fun _ => joined_ge μ Q _ _))

end CutOverlaps.PlaneGain
