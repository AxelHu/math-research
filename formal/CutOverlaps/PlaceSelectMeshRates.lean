import CutOverlaps.PlaceSelectMeshTarget

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

private theorem cost {C L r : ℕ} {x : ℝ} (hx : 0 ≤ x) (pos : 1 ≤ r) (first : n ≤ r)
    (large : 1 ≤ Scale.resolution (2*x)) :
    ((C*(L*r+1)^2*(depth (2*x)+n+1) : ℕ):ℝ) ≤
      ((4*C*(L+1)^2:ℕ):ℝ) * (r:ℝ)^3 * Scale.resolution (2*x) := by
  let R := Scale.resolution (2*x)
  have hr : (1:ℝ) ≤ r := by exact_mod_cast pos
  have left : (L:ℝ)*r+1 ≤ (L+1:ℝ)*r := by linarith only [hr]
  have h₁ : R ≤ r*R := le_mul_of_one_le_left (by exact (zero_le_one.trans large)) hr
  have h₂ : (r:ℝ) ≤ r*R := le_mul_of_one_le_right (by positivity) large
  have right : (depth (2*x):ℝ)+n+1 ≤ 4*(r:ℝ)*R := by
    have nf : (n:ℝ) ≤ r := Nat.cast_le.mpr first
    have de : (depth (2*x):ℝ) ≤ 2*R := depth_le (by positivity)
    linarith only [de,nf,hr,h₁,h₂]
  push_cast
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) left 2)
    (Nat.cast_nonneg C)) right (by positivity) (by positivity)).trans_eq
      (by unfold R; ring)

theorem guard_room {ζ : ℝ} (pos : 0 < ζ) (C L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, n ≤ x →
      let m := L*n*⌈x^2⌉₊
      C*m ≤ depth x ∧ C*(m+1)^2*(depth (2*x)+n+1) ≤ depth ((2+ζ)*x) := by
  filter_upwards [Trial.GuardPower.scales pos (C*L) (4*C*(L+1)^2)] with n good
  intro x hx m
  obtain ⟨positive,first,_,large,left,right⟩ := good x hx
  have nn := (Nat.cast_nonneg _).trans hx
  unfold m
  rw [Nat.mul_assoc L n]
  constructor
  · rw [←Nat.mul_assoc C L]
    exact_mod_cast left.trans (depth_ge _)
  apply Nat.cast_le (α := ℝ) |>.mp
  refine (cost nn positive first large).trans ?_
  refine (mul_le_mul_of_nonneg_right right (Scale.resolution_pos _).le).trans ?_
  rw [add_mul,mul_comm (Scale.resolution (ζ*x)),←LongRow.resolution_step]
  exact depth_ge _

end Shield

end CutOverlaps.History.Sets
