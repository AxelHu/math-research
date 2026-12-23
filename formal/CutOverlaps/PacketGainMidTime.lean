import CutOverlaps.PacketGainMidBudget

/-! Uniform resolution costs across every intermediate
window, including the first one. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps Filter
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Phase Probe Decision Angles
namespace Stage
variable {ε θ : ℝ} {L₀ V R₀ N₀ : ℕ} {C : ℝ}
    (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)

local notation "Tᵤ" => Scale.Support G.family.system n
local notation "P" => (G.family.system.letters.card:ℝ)
local notation "T" => (Nat.cast ((5+R₀)*n:ℕ) * symbolCost G)

theorem line_cost (R₀ V L₀ : ℕ) {M : ℝ} :
    ∀ᶠ n : ℕ in atTop, ∀ i : ℕ,
      let hi := depth (Defect.resolution n i/4)
      V*n+L₀*n ≤ hi ∧
      2+P*n+M+((4*n:ℕ):ℝ)*symbolCost G+
        ((↑((5+R₀)*n:ℕ):ℝ)*symbolCost G)+hi+↑(L₀*n:ℕ) ≤
          PacketGain.precision (Defect.resolution n i/2) := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (V+L₀),
    Localization.linear (2+M) (P+4*symbolCost G+(5+R₀)*symbolCost G+L₀)]
    with n big late le
  intro i hi
  have low : (n:ℝ)*n ≤ (hi:ℝ) := by
    have pos : 0 ≤ Defect.resolution n i := by unfold Defect.resolution; positivity
    refine (Localization.quadratic n i).trans ((Scale.resolution_mono ?_).trans (depth_ge _))
    linarith only [pos]
  have pay : ((n*n+hi:ℕ):ℝ) ≤ PacketGain.precision (Defect.resolution n i/2) :=
    Nat.cast_le.mpr (pressure_room big i)
  constructor
  · rw [←add_mul]
    exact (Nat.mul_le_mul_right n late).trans (by exact_mod_cast low)
  push_cast at pay ⊢
  linarith only [le,pay]

end Stage
end DistinctPressure.PacketGain
