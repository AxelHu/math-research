module
public import PriceFrame.Full
public import PriceFrame.Prefix

@[expose] public section

/-!
# Direct-cost estimate with geometric scales

The estimate uses the rank on each original band separately. In
particular the scale ratio 1/8 costs the factor 8/7. There is no
lower bound on a scale.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

open PhasePrices.Transfer
open scoped BigOperators

variable {I : Type} {J W : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    {F : Type} [Field F] [Fintype F] [AddCommGroup W] [Fintype W] [Module F W]

/-- A positive witnessed correlation bounds the sum of deficits.
The geometric tail is paid once for each individual level rank. -/
theorem total_deficit (t : I → J) (c : J) (hc : ∀ j, j ≤ c)
    (U V : (Matrix I I F)ˣ) (a b : I → W → ℂ)
    (r s : (↥(band t c) → W) → ℂ)
    (hr : ∀ z, ‖r z‖ ≤ 1) (hs : ∀ z, ‖s z‖ ≤ 1)
    (ε : J → ℝ) (h0 : ∀ j, 0 ≤ ε j) (h1 : ∀ j, Real.exp 1 * (2 * ε j) ≤ 1)
    (ha : ∀ i, t i ≠ c → Close (a i) (ε (t i)))
    (hb : ∀ i, t i ≠ c → Close (b i) (ε (t i)))
    {d : ℕ} (hd : Fintype.card W ≤ 2 ^ d)
    {q C l : ℝ} (hq0 : 0 ≤ q) (hq : q < 1) (hC : 0 ≤ C)
    (τ : J → ℝ) (ht : ∀ j ≠ c, 0 ≤ τ j)
    (hg : ∀ i ≠ c, ∀ j ≠ c, i < j → τ j ≤ q * τ i)
    (he : ∀ j ≠ c, ε j ^ 2 ≤ C * τ j)
    (hw : Real.exp (-l) ≤
      ‖𝔼 z : I → W, r (fun i => evaluate U.val z i.val) * s (fun i => evaluate V.val z i.val) *
        ∏ i with t i ≠ c, a i (evaluate U.val z i) * b i (evaluate V.val z i)‖) :
    costRate / 4 * ∑ i with t i ≠ c, deficit (a i) (b i) ≤
      l + 4 * slope W d * ((C / (1 - q)) *
        ∑ j ∈ univ.erase c, (rows (V.val - U.val) (band t j)).rank * τ j) := by
  have hh := Real.exp_le_exp.mp (hw.trans (full_transfer t c U V a b r s hr hs ε h0 h1 ha hb hd))
  have down : ∀ j ∈ univ.erase c, ∀ i, i ≤ j → i ∈ univ.erase c := by
    intro j hj i hi
    exact mem_erase.mpr ⟨(hi.trans_lt (lt_of_le_of_ne (hc j) (mem_erase.mp hj).1)).ne,mem_univ _⟩
  have hh' := rank_cost (V.val - U.val) t (univ.erase c) down hq0 hq
    (fun i hi => ht i (mem_erase.mp hi).1)
    (fun i hi j hj => hg i (mem_erase.mp hi).1 j (mem_erase.mp hj).1)
    ε hC (fun j hj => he j (mem_erase.mp hj).1)
  have hp : 0 ≤ slope W d := costRate_pos.le.trans (cost_le_slope W d)
  have hbound := mul_le_mul_of_nonneg_left hh' (show 0 ≤ 4 * slope W d by positivity)
  linarith only [hh,hbound]

end
end PhasePrices.Frame
