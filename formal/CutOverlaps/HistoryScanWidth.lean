import CutOverlaps.HistoryScanFinite
import CutOverlaps.ClockPacketAffordable

/-! Buy the forward estimate and pick the extra guard digits
before making the layer width large. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

variable [Fintype A] (p : Normal F K D I V i r)
    {J s : ℕ} {T : Set (Path q.R)}
    (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)

open Clock (Reserve entryFee unitFee)
variable {C E P U N : ℕ} {τ θ ρ : ℝ}

open Clock (totalDepth)
variable {Q : ℕ → Pack A} {n₀ s₀ h₀ : ℕ → ℕ} {M : ℕ}

include cap in
theorem affordable {σ₀ : ℝ} (reg : Clock.Regime σ₀ ρ θ P l n)
    (big : (J:ℝ)+5 ≤ θ*n) (span : width q φ ≤ P*n)
    (typ : Typical q φ I l (l*width q φ) n θ)
    (unit : θ ≤ 1) (small : ((reserveIndex P:ℝ)+6)*θ ≤ τ) :
    Reliable q p l ((P+1)*l*n) (l*width q φ) (τ*l*n) := by
  have cost : l*width q φ ≤ P*l*n := by
    rw [Nat.mul_comm P,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ span
  have le : l*width q φ + l ≤ (P+1)*l*n := by
    rw [Nat.succ_mul,Nat.add_mul]
    exact Nat.add_le_add cost (Nat.le_mul_of_pos_right _ reg.size)
  intro a ha
  refine (typ.forward p cap le a ha).trans ((fee_cost reg.pos unit big reg.rows cost).trans ?_)
  rw [mul_assoc τ]
  exact mul_le_mul_of_nonneg_right small (by positivity)

theorem tune (pb : 0 < B) (pe : 0 < e) (pt : 0 < τ) (C d : ℕ) :
    ∃ a b : ℕ, 1 ≤ b+a ∧ B*period a ≤ e ∧
      ((C:ℝ)+2)*((a+2)*d+1) ≤ τ/4*(b+a) := by
  obtain ⟨a,sa⟩ := (Clock.period_small (div_pos pe pb)).exists
  obtain ⟨b,big⟩ := exists_nat_gt ((((C:ℝ)+2)*(((a:ℝ)+2)*d+1))/(τ/4))
  refine ⟨a,b+1,by omega,by rw [mul_comm];exact (le_div_iff₀ pb).mp sa,?_⟩
  have k := (div_lt_iff₀ (by positivity : 0 < τ/4)).mp big
  rw [Nat.cast_succ]
  linarith only [k,pt,mul_nonneg pt.le (Nat.cast_nonneg (α := ℝ) a)]

end CutOverlaps.History.Sets.Scan
