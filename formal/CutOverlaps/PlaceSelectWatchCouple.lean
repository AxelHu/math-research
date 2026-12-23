import CutOverlaps.PlaceSelectWatchPower

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Pack
open Cells DistinctPressure DistinctPressure.PacketGain TestGeometry
variable (q : Pack A) {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)

local notation "run" => RealMultipliers.word φ

variable {c : Locate.Atlas I V} {C α : ℝ} {V₀ M E B : ℕ} (d : Disks.Ground F K D I V i r)

include d in
theorem enough (cost : (V₀+6)*k ≤ l*B) (hn : 0 < n) (hk : 0 < k)
    (low : q.Contracts φ I (B*n)) (w : Word q.R l) :
    Locate.attr φ (q.row w) ≤ period (V₀*(n*k)+2+(3+1)*(n*k)) := by
  refine (q.row_cost d low _ d.origin).trans (Jet.anti ?_)
  have h := Nat.mul_le_mul_right n cost
  rw [Nat.mul_assoc l, Nat.mul_assoc, Nat.mul_comm k n, Nat.add_mul] at h
  have live := Nat.mul_pos hn hk
  omega

theorem power (fixed : Locate.Fixed d c C (n*k)) (high : E ≤ k)
    (reach : (3*M+5:ℕ) ≤ α*V₀) (mass : q.Spread d.base n α E)
    (thin : ∀ w : Word q.R l, Locate.attr φ (q.row w) ≤ period (V₀*(n*k)+2+(3+1)*(n*k))) :
    Locate.Power (q.roll l) (fun w => run (q.row w) 0) (V₀*(n*k)+2)
      (period ((3*M+3+1)*(n*k))) := by
  apply q.coupled d
  · intro w
    have live : (1:ℝ) ≤ c.K := by exact_mod_cast c.charge
    have cap : Locate.weight d ≤ (2:ℝ)^(n*k) :=
      (le_mul_of_one_le_left (Locate.weight_pos d).le (show 1 ≤ 48*(c.K:ℝ)
        by linarith only [live])).trans fixed.speed
    exact (mul_le_mul cap (thin w) (norm_nonneg _) (by positivity)).trans
      (Locate.pay (by omega))
  intro z
  refine (mass _ z).trans (tolerance_anti ?_)
  push_cast at reach ⊢
  have a : (E:ℝ) ≤ k := by exact_mod_cast high
  linarith only [mul_le_mul_of_nonneg_right reach
      (show 0 ≤ (n:ℝ)*k by positivity),mul_le_mul_of_nonneg_right a (Nat.cast_nonneg n)]

end Pack

end CutOverlaps.History.Sets
