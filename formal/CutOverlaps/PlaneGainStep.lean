import CutOverlaps.PlaneGainCarry
import CutOverlaps.GroupGainCoupled

/-! Transfer the planar increment to the signed scalar deficit. Only
the old noise and its sum with the discretised difference need a
lossless projection. Discretising separately costs two bits. -/

noncomputable section
open MeasureTheory Set Filter
namespace CutOverlaps.PlaneGain
open GroupGain Dictionary Cells

def Fits {X B : Type*} (e : Code) (x : X → ℤ × ℤ) (L : ℕ) (Δ : B → ℂ) : Prop :=
  InjOn e (range x) ∧
  InjOn e (range (fun t : X × B => x t.1 + planeBin L (Δ t.2)))

def difference {X : Type*} (x : X → ℤ × ℤ) (z : X × X) := x z.1 - x z.2

universe u
variable {X B : Type u}
  [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X]
  [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
  (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure B) [IsProbabilityMeasure Q]
  {L : ℕ} {δ c : ℝ}

theorem affine {Δ : B → ℂ} (inc : PlaneIncrement Q L δ c Δ)
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (e : Code) (x : X → ℤ × ℤ) (good : Fits e x L Δ) :
    c/2 * ((2-δ)*L - GroupGain.cost μ (fun t => e (x t))) ≤
      GroupGain.joined μ Q (fun t => e (x t)) (fun b => e (planeBin L (Δ b))) -
        GroupGain.cost μ (fun t => e (x t)) := by
  by_cases low : GroupGain.cost μ x ≤ (2-δ)*L
  · have h : (2-δ)*L - GroupGain.cost μ x ≤ 2*L := by
      linarith only [cost_nonneg μ x,mul_nonneg hd (Nat.cast_nonneg L : (0:ℝ) ≤ L)]
    have w := (mul_le_mul_of_nonneg_left h (div_nonneg hc (by norm_num : (0:ℝ) ≤ 2))).trans_eq
      (show c/2*(2*L) = c*L by ring)
    rw [cost_eq μ e x good.1,GroupGain.joined]
    simp only [← map_add]
    rw [cost_eq _ _ _ good.2]
    exact w.trans (le_sub_iff_add_le'.mpr (inc μ x low))
  · have g := joined_ge μ Q (fun t => e (x t)) (fun b => e (planeBin L (Δ b)))
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos (div_nonneg hc (by norm_num : (0:ℝ) ≤ 2)) ?_) (sub_nonneg.mpr g)
    rw [cost_eq μ e x good.1]
    exact sub_nonpos.mpr (le_of_not_ge low)

theorem projected_step {a b : B → ℂ} (inc : PlaneIncrement Q L δ c (fun z => a z - b z))
    (hd : 0 ≤ δ) (hc : 0 ≤ c) (e : Code) (x : X → ℤ × ℤ)
    (good : Fits e (difference x) L (fun z => a z - b z)) :
    let u := fun t => e (x t)
    c/2 * ((2-δ)*L - GroupGain.cost (μ.prod μ) (GroupGain.gap u u)) ≤
      (GroupGain.joined μ Q u (fun z => e (planeBin L (a z))) - GroupGain.cost μ u) +
      (GroupGain.joined μ Q u (fun z => e (planeBin L (b z))) - GroupGain.cost μ u) + 2 := by
  let u := fun t => e (x t)
  have A := affine (μ.prod μ) Q (L := L) (δ := δ) (c := c)
    (Δ := fun z => a z - b z) inc hd hc e (difference x) good
  have B := carry_diff ((μ.prod μ).prod Q) L e
    (fun z => difference x z.1) (fun z => a z.2) (fun z => b z.2)
  have C := coupled_bound μ μ Q u u (fun z => e (planeBin L (a z))) (fun z => e (planeBin L (b z)))
  have combine {w y z d p q v : ℝ} (h₁ : w ≤ y - d) (h₂ : y ≤ z + 2)
      (h₃ : z - d ≤ p + q - (v + v)) : w ≤ (p-v) + (q-v) + 2 := by linarith
  simp only [map_add,map_sub,difference] at A B
  exact combine A B C

end CutOverlaps.PlaneGain
