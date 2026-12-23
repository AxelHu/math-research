import CutOverlaps.HistoryCylinderPropagation
import CutOverlaps.HistoryBridgeLimits

/-! The anchor may be repeated any linearly growing number of
times. No equality or divisibility constraint on the clock is used. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Cylinder
open Jet

variable {n d D : ℕ} {x y z R r K B M a b c h t η : ℝ} {F G H : ℝ → ℝ}
local notation "seg" => Icc (0:ℝ) 1
variable {q δ σ L : ℝ} {u v : ℝ → ℝ}
open Scaled
open Phase (period period_pos)
variable {U V A S : ℝ → ℝ}

def Fast (w : ℕ → ℝ) : Prop :=
  (∀ m, w m ∈ Icc (0:ℝ) 1) ∧
  ∀ E : ℕ, ∃ d : ℕ, 0 < d ∧ ∀ᶠ m in atTop, (w m)^d ≤ period (E*m)

theorem fast {k : ℕ → ℕ} (growth : ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ b*k m)
    (pos : 0 ≤ c) (lt : c < 1) : Fast (fun m => c^(k m)) := by
  refine ⟨fun m => ⟨pow_nonneg pos _,pow_le_one₀ pos lt.le⟩,?_⟩
  intro E
  obtain ⟨b,large⟩ := growth
  obtain ⟨d,hd,h⟩ := Jet.exponent pos lt (E*b)
  refine ⟨d,hd,?_⟩
  filter_upwards [large] with m le
  rw [←pow_mul,Nat.mul_comm]
  refine (h _).trans (Jet.anti ?_)
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ le

theorem Fast.more {w : ℕ → ℝ} (h : Fast w) (E d : ℕ) :
    ∃ D ≥ d, ∀ᶠ m in atTop, (w m)^D ≤ period (E*m) := by
  obtain ⟨D,_,ok⟩ := h.2 E
  exact ⟨max d D,le_max_left _ _,ok.mono (fun m hm =>
    (pow_le_pow_of_le_one (h.1 m).1 (h.1 m).2 (le_max_right _ _)).trans hm)⟩

theorem grows {k : ℕ → ℕ} (growth : ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ b*k m) :
    Tendsto k atTop atTop := by
  obtain ⟨b,large⟩ := growth
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [large,eventually_gt_atTop (b*N)] with m le gt
  exact le_of_not_gt fun bad => gt.not_ge (le.trans (Nat.mul_le_mul_left _ bad.le))

theorem speed {k : ℕ → ℕ} (growth : ∃ b : ℕ, ∀ᶠ m : ℕ in atTop, m ≤ b*k m)
    (pos : 0 < |c|) (lt : |c| < 1) (E : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, ∃ D ≥ d, Speed (fun m => c^(k m)) d D E N := by
  have h := fast growth pos.le lt
  obtain ⟨d,hd,low⟩ := h.2 (E+1)
  refine ⟨d,hd,?_⟩
  intro N
  obtain ⟨D,le,high⟩ := h.more (N+1) d
  refine ⟨D,le,?_,?_,?_,?_⟩
  · simp only [abs_pow]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one pos.le lt).comp (grows growth)
  · exact fun m => by rw [abs_pow]; exact pow_pos pos _
  · simpa only [abs_pow] using low
  simpa only [abs_pow] using high

end CutOverlaps.History.Cylinder
