import CutOverlaps.PacketGainMidProof

/-! Fixing the restart length fixes a linear bound for the
stopped word. The alphabet enters only in a cutoff in n. -/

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

open History.Tail
variable {d α : ℝ} {J₀ B₀ : ℕ}

def restart_length (G : Generators σ) (B : ℕ) :=
  ⌈((B:ℝ)+1)/(-Pressure.bits G.family.system.hi)⌉₊

theorem restart_short (p : Sep D α)
    (room : toll D + B₀*(p.extra+toll D) < n)
    (i : (p.restart n B₀).A) :
    ((p.restart n B₀).piece i).length ≤ restart_length G B₀*n := by
  have upper : ((p.restart n B₀).piece i).cost ≤ ((B₀:ℝ)+1)*n :=
    (p.restart_cost n B₀ i).2.trans (by linarith only [room,toll_nn D])
  have bound := ((p.restart n B₀).piece i).cost_controls_length.trans upper
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ (neg_pos.mpr G.family.system.bits_hi_neg)).mpr bound

def Stopped (p : Sep D α) (n J₀ B₀ : ℕ) :=
  (∀ i, ((p.restart n B₀).piece i).length ≤ restart_length G B₀*n) ∧
  ∀ (s t j : ℕ) [NeZero s] (I : Type) [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype I] (ξ : Measure I) [IsProbabilityMeasure ξ]
    (δ : Piece G) (marks : Fin s → Piece G) (L : I → Piece G),
    δ.length ≤ n → (∀ i, (marks i).length ≤ n) → (∀ i, (L i).length ≤ n) →
    ∀ i < J₀, Localization.Located (t := t) (j := j) ξ δ marks L
      (p.restart n B₀).ν (p.restart n B₀).piece n i (restart_length G B₀)

theorem stopped (p : Sep D α) (ready : Localization.Ready G J₀ d B₀)
    (ha : d ≤ α) (small : α ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Stopped D p n J₀ B₀ := by
  filter_upwards [ready (restart_length G B₀),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      (toll D + B₀*(p.extra+toll D)))] with n good room
  refine ⟨restart_short D p room,?_⟩
  intro s t j _ I _ _ _ ξ _ δ marks L cut fixed bridge i hi
  exact good D α p ha small room s t j I ξ δ marks L cut fixed bridge i hi.le

end Stage
end DistinctPressure.PacketGain
