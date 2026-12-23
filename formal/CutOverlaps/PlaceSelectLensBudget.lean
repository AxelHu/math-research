import CutOverlaps.PlaceSelectLensSite
import CutOverlaps.PlaceSelectLensLimit

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Lens
open DistinctPressure DistinctPressure.PacketGain Probe
open Cells Decision Angles

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (d : Disks.Ground F K D I V i r)
    {ε θ C L : ℝ} {T N B R : ℕ} (a : Precision D ε θ)

open Grid

structure Budget (d : Disks.Ground F K D I V i r) (a : Precision D ε θ)
    (C L : ℝ) (N T B R : ℕ) : Prop where
  positive : 0 < N
  room : 1 ≤ a.η*N
  cap : (4*C+2*T+3)*11 * tolerance (a.η*N) ≤ 1
  boxes : ∃ b c : ℕ, footprint d.data.maximum (C^3) ≤ b ∧ fee d C L R ≤ c ∧
    listCost T b B c * tolerance ((D-a.α)*N) ≤ Probe.allowance R/R

theorem linear_fee (C L : ℝ) (R : ℕ) :
    fee d C L R = fee d C L 1 * R := by
  simp only [fee,distanceFee,compareCost,Nat.cast_one]
  ring

theorem budgets (pc : 0 ≤ C) (M : ℝ) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ T B R : ℕ, 0 < R → (T:ℝ) ≤ M*n →
      B*tolerance (θ*n) ≤ 1 → R*tolerance (a.κ/2*n) ≤ 1 → Budget d a C L n T B R := by
  obtain ⟨K,big⟩ := exists_nat_ge (max (footprint d.data.maximum (C^3)) (fee d C L 1))
  filter_upwards [a.gate_bound (11*C+8) (11*M) (by positivity),
    list_bound a K M,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (1/a.η))]
    with n cap limit live room
  intro T B R hr time list cand
  refine ⟨live,(div_le_iff₀' a.entropy).mp room,?_,K,K*R,(le_max_left _ _).trans big,?_,
    limit T B R hr time list cand⟩
  · have h := cap (11*T) (by push_cast;linarith only [time])
    push_cast at h
    exact (mul_le_mul_of_nonneg_right (by linarith : (4*C+2*T+3)*11 ≤
      4*(11*C+8)+2*(11*(T:ℝ))+3) (tolerance_pos _).le).trans h
  rw [linear_fee,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans big) (Nat.cast_nonneg _)

end Lens

end CutOverlaps.History.Sets
