import CutOverlaps.GroupGainCarry
import CutOverlaps.GroupGainCoupled

/-! Use the increment condition on the low entropy side only.
Multiplying a signed deficit by the increment coefficient gives
one affine estimate that can be averaged over all labels. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.GroupGain
open Dictionary Cells

universe u
variable {X Y B : Type u}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace Y] [MeasurableSingletonClass Y] [Fintype Y]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
  (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}

theorem Increment.affine {Δ : B → ℝ} (inc : Increment Q L δ c Δ)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (u : X → ℤ) :
    c * ((1-δ)*L - cost μ u) ≤ joined μ Q u (fun b => bin L (Δ b)) - cost μ u := by
  by_cases low : cost μ u ≤ (1-δ)*L
  · have h : (1-δ)*L - cost μ u ≤ L := by
      linarith only [cost_nonneg μ u,mul_nonneg hd (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
    exact (mul_le_mul_of_nonneg_left h hc).trans (le_sub_iff_add_le'.mpr (inc μ u low))
  · exact (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (le_of_not_ge low))).trans
      (sub_nonneg.mpr (joined_ge μ Q u _))

theorem coupled_increment {a b : B → ℝ} (inc : Increment Q L δ c (fun z => a z - b z))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (u : X → ℤ) (v : Y → ℤ) :
    c * ((1-δ)*L - cost (μ.prod ν) (gap u v)) ≤
      (joined μ Q u (fun z => bin L (a z)) - cost μ u) +
      (joined ν Q v (fun z => bin L (b z)) - cost ν v) + 1 := by
  have A := Increment.affine (L := L) (δ := δ) (c := c) (Δ := fun z => a z - b z)
    (μ.prod ν) Q inc hd hc (gap u v)
  have B := carry_difference ((μ.prod ν).prod Q) L
    (fun z => gap u v z.1) (fun z => a z.2) (fun z => b z.2)
  have C := coupled_bound μ ν Q u v (fun z => bin L (a z)) (fun z => bin L (b z))
  have combine {x y z d p q u₀ v₀ : ℝ} (h₁ : x ≤ y - d) (h₂ : y ≤ z + 1)
      (h₃ : z - d ≤ p + q - (u₀ + v₀)) : x ≤ (p-u₀) + (q-v₀) + 1 := by linarith
  exact combine A B C

end CutOverlaps.GroupGain
