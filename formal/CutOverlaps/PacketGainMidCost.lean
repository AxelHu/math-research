import CutOverlaps.PacketGainMidTime

/-! The front precision only has to pay a fixed linear price
after the restart and gate length bounds have been chosen. -/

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

structure MiddleCost (D : Distortion.Data G.map Line.segment) (a : Accuracy ε θ)
    (n c N V R : ℕ) (C : ℝ) : Prop where
  big : 2 ≤ C
  large : 2*D.maximum ≤ C
  bound : Budget D a C 1 N V ⌊(2:ℝ)^(θ*N)⌋₊ (Fintype.card (Scale.Support G.family.system n))
  small : 4*period (c*n) ≤ tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G)
  narrow : period (c*n) ≤ tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G)*period (V+N)
  price : ∀ i : ℕ,
    let hi := depth (Defect.resolution n i/4)
    V+N ≤ hi ∧ ∃ b : ℝ, (2:ℝ)^(((4*n:ℕ):ℝ)*symbolCost G) *
      period (PacketGain.precision (Defect.resolution n i/2)) < b ∧
      (2*Fintype.card (Scale.Support G.family.system n))*C*b ≤
        tolerance (Nat.cast ((5+R)*n:ℕ) * symbolCost G)*period hi*period N

def front_price (G : Generators σ) (R V L : ℕ) :=
  ⌈(5+R)*symbolCost G+V+L⌉₊

theorem middle_costs (pos : 0 < L₀) (small : P ≤ a.κ*L₀) (V R₀ : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ c ≥ front_price G R₀ V L₀,
      MiddleCost D a n c (L₀*n) (V*n) R₀ (2*D.maximum) := by
  let C := 2*D.maximum
  have pc : 2 ≤ C := by unfold C; linarith only [D.large]
  have posC : 0 < C := by linarith only [pc]
  have cap : C ≤ (2:ℝ)^Pressure.bits C := (pow_bits posC).symm.le
  filter_upwards [eventually_ge_atTop 2, tail_budget D a posC.le pos small V,
    line_cost (G := G) R₀ V L₀ (M := Pressure.bits C)] with n hn test cost
  intro c hc
  have lo : 2 ≤ V*n+L₀*n := hn.trans ((Nat.le_mul_of_pos_left n pos).trans
    (Nat.le_add_left _ _))
  have fee : (5+R₀)*symbolCost G+V+L₀ ≤ c := Nat.ceil_le.mp hc
  have room : Nat.cast ((5+R₀)*n:ℕ) * symbolCost G + ↑(V*n+L₀*n:ℕ) ≤ c*(n:ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg n)]
  obtain ⟨tight,narrow⟩ := pay_narrow lo room
  refine ⟨pc,le_rfl,test,tight,narrow,?_⟩
  intro i
  exact ⟨(cost i).1,pay_window posC.le cap (Localization.actual_cap G n) (cost i).2⟩

end Stage
end DistinctPressure.PacketGain
