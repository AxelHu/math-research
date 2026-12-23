import CutOverlaps.PlaceSelectWatchGate

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open Cells DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {T N M L : ℕ} {C ε θ : ℝ} (a : Precision D ε θ)

def Lists {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (f : Y → ℂ) (N : ℕ) (θ β : ℝ) :=
  Nonempty (Tails ν f N ⌊(2:ℝ)^(θ*N)⌋₊ β)

def Count (C : ℝ) (M T L m : ℕ) :=
  ∀ R : ℕ, 0 < R → (R:ℝ) ≤ (2:ℝ)^(M*m) →
    Budget d a C 4 (L*m) (T*(L*m)) ⌊(2:ℝ)^(θ*(L*m:ℕ))⌋₊ R

theorem count (pc : 0 ≤ C) (pos : 0 < L)
    (cap : (M:ℝ) ≤ a.κ/2*L) (T : ℕ) :
    ∀ᶠ m : ℕ in atTop, Count d a C M T L m := by
  have top : Tendsto (fun m : ℕ => L*m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m pos) tendsto_id
  filter_upwards [top.eventually (budgets d a pc (T:ℝ) 4)] with m ok
  intro R positive low
  refine ok _ _ _ positive (by rw [Nat.cast_mul]) (Stage.absorbed (Nat.floor_le (by positivity))) ?_
  apply Stage.absorbed
  rw [← Real.rpow_natCast] at low
  refine low.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  rw [Nat.cast_mul,Nat.cast_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _)

theorem precision_choice (M : ℕ) :
    ∃ L : ℕ, 0 < L ∧ (M:ℝ) ≤ a.κ/2*L := by
  obtain ⟨L,h⟩ := exists_nat_gt (M/(a.κ/2))
  refine ⟨L+1,Nat.succ_pos _,(div_le_iff₀' (half_pos a.room)).mp ?_⟩
  exact h.le.trans (Nat.cast_le.mpr (Nat.le_succ L))

end Lens
namespace Pack

open Cells DistinctPressure.PacketGain

/-- An independent product of whole packets, all at a deterministic
row length, giving a near-maximal derivative reading on the stationary set. -/
def Macro (q : Pack A) (φ : A → ℂ → ℂ) (I K : Set ℂ) (D : ℝ)
    (b L M T : ℕ) (η : ℝ) : Prop :=
  ∀ N : ℕ, L*b ≤ N → ∃ j : ℕ, j ≤ M*N/b ∧ ∃ label : Cells (Word q.R j),
    (∀ w : Word q.R j, Shield.cost φ (q.row w) 0 ≤ ↑(T*N:ℕ)) ∧
    (∀ w w', w' ∈ label.atPoint w → ∀ y ∈ I,
      dist (RealMultipliers.word φ (q.row w) y) (RealMultipliers.word φ (q.row w') y) ≤ period N) ∧
    (∀ y ∈ K, (D-η)*N ≤ entropy (q.roll j) univ
      (Lens.polar D N (fun w => deriv (RealMultipliers.word φ (q.row w)) y)) label)

end Pack

end CutOverlaps.History.Sets
