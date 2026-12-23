import CutOverlaps.PlaceSelectPulseGrid
import CutOverlaps.PlaceSelectPulseMass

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

variable [Nonempty B] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (flat : ∀ b, ν.real {b} = (Fintype.card B:ℝ)⁻¹)
    {F : RealMultipliers.OpenFamily Ω q.map}
    (c : Core F K) (real : q.real) (d : Separated W q K l)

include c real d flat

theorem cell_mass (V : Submodule ℝ ℂ) (m : ℕ) (w : Path A) :
    (law W ν).μ.real
        ((productLabel (onQuotient q.factor q.b V) (n*(m+1))).atPoint w) ≤
      n * (Fintype.card B:ℝ) * (gain V K * (2:ℝ)^(l*(m+1)))^(finrank ℝ V) *
        ((Fintype.card B:ℝ)⁻¹)^m := by
  let Y := productLabel (onQuotient q.factor q.b V) (n*(m+1))
  let U := lay W ⁻¹' Y.atPoint w
  obtain ⟨a,ha⟩ := c.live
  let P := fun v => multiply (affine q.factor q.b) (n*(m+1)) v a
  let X : U → V := fun z => ⟨P (lay W z.val) - P w,
    (observe _ _ _ _ _ _).mp z.property a⟩
  have bound (z) : ‖X z‖ ≤ diam K := by
    change ‖P (lay W z.val) - P w‖ ≤ _
    rw [←dist_eq_norm]
    exact dist_le_diam_of_mem c.compact.isBounded (maps c real _ ha _) (maps c real _ ha _)
  obtain ⟨G,size,code,close⟩ := grid V (l*(m+1)) X bound
  let R := (Fin n × B) × (Fin (finrank ℝ V) → G)
  let f : U → R := fun z => ((z.val.1,z.val.2 0),code z)
  have control (u v : U) (h : f u = f v) : block 1 m u.val.2 = block 1 m v.val.2 := by
    have i : u.val.1 = v.val.1 := congrArg (fun p : R => p.1.1) h
    have head : u.val.2 0 = v.val.2 0 := congrArg (fun p : R => p.1.2) h
    have near := close u v (congrArg Prod.snd h)
    change dist (P (lay W u.val) - P w) (P (lay W v.val) - P w) < _ at near
    rw [dist_sub_right,lay,lay,i] at near
    exact Classical.byContradiction fun ne => near.not_ge (partial_gap c real d ha ha _ head ne)
  refine (budget W ν flat (Y.meas w) f control).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold R
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_fin,Fintype.card_coe]
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) size _) (by positivity)

end Pulse
end Variation

end CutOverlaps.History.Sets
