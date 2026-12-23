import CutOverlaps.PlaceSelectPulseCover

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers
variable {B : Type*} [NeZero n] {V : Submodule ℝ ℂ} {q : Frame A}
namespace Pulse
variable (W : B → Word A n)

open scoped ENNReal
variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    (ν : Measure B) [IsProbabilityMeasure ν]

open DistinctPressure

theorem mincost {U : Type*} [MeasurableSpace U] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {Y : Cells U} {Q : ℝ} (small : ∀ u, ρ.real (Y.atPoint u) ≤ Q) :
    -Pressure.bits Q ≤ H ρ Y := by
  rw [H,Cells.entropy,setIntegral_univ]
  conv_lhs =>
    rw [←one_mul (-Pressure.bits Q),←smul_eq_mul,←probReal_univ (μ := ρ),←integral_const]
  apply integral_mono_ae (integrable_const _) (Cells.score_integrable _ _ _ _)
  filter_upwards [Angles.live_ae ρ Y] with u hu
  have e : Cells.score ρ univ Y (Cells.blank U) u = -Pressure.bits (ρ.real (Y.atPoint u)) := by
    simp [Cells.score,Cells.pointCost,Cells.pair,Cells.blank_at,Pressure.bits,CutOverlaps.bits,neg_div]
  exact (neg_le_neg (Pressure.bits_le hu (small u))).trans_eq e.symm

def fee (n : ℕ) (B : Type*) [Fintype B] (V : Submodule ℝ ℂ) (K : Set ℂ) :=
  Pressure.bits (n*(Fintype.card B:ℝ)) + (finrank ℝ V:ℝ)*Pressure.bits (gain V K)


variable [Nonempty B] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (flat : ∀ b, ν.real {b} = (Fintype.card B:ℝ)⁻¹)
    {F : RealMultipliers.OpenFamily Ω q.map}
    (c : Core F K) (real : q.real) (d : Separated W q K l)

include c real d flat

theorem information (V : Submodule ℝ ℂ) (m : ℕ) :
    (m:ℝ)*Cylinder.count B ≤
      (law W ν).cost (onQuotient q.factor q.b V) (n*(m+1)) +
        (m+1:ℝ)*(finrank ℝ V:ℝ)*l + fee n B V K := by
  have h := mincost (cell_mass W ν flat c real d V m)
  have gp := gain_pos V K
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hb : (0:ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos
  have inv : Pressure.bits ((Fintype.card B:ℝ)⁻¹) = -Cylinder.count B := by
    rw [Pressure.bits,Real.log_inv,neg_div]
    rfl
  rw [Pressure.bits_mul (by positivity) (by positivity),
    Pressure.bits_mul (by positivity) (by positivity),Pressure.bits_pow,
    Pressure.bits_mul gp (by positivity),Pressure.bits_pow,Pressure.bits_two,
    Pressure.bits_pow,inv] at h
  push_cast at h
  unfold Law.cost fee
  linarith

end Pulse
end Variation

end CutOverlaps.History.Sets
