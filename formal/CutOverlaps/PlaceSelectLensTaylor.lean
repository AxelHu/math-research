import CutOverlaps.PlaceSelectLensSingle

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

local notation "run" => RealMultipliers.word φ

variable {J P G H : List A} {y z w : ℂ} {C L W M u δ ρ : ℝ}

local notation "U" => correction (φ := φ)
local notation "B₀" => Window (φ := φ) J P G y W M u δ ρ

include d

theorem Window.height (hy : y ∈ I) (band : B₀) :
    ‖U P J (run G y)‖ ≤ M * ‖deriv (run G) y‖ * u := by
  have pos := d.large P (d.base.sys.sub (d.stays G hy))
  have h := band.upper
  rw [chain d _ _ hy,norm_mul,dist_eq_norm] at h
  rw [correction,norm_div,div_le_iff₀ pos]
  exact h.trans_eq (by ring)

theorem Window.taylor (hy : y ∈ I) (hz : z ∈ I) (pu : 0 < u)
    (short : u ≤ δ) (small : δ ≤ 1/2) (pw : 0 ≤ W)
    (band : B₀) (hit : dist (run J (run G y)) (run P (run G z)) < ρ) :
    ‖(z-y)*deriv (run G) y-U P J (run G y)‖ ≤
      residue d.data.maximum d.data.loss M * ‖deriv (run G) y‖ * u * δ := by
  have pos := d.large P (d.base.sys.sub (d.stays G hy))
  have nn := d.data.loss_nn
  have close := (band.location d hy hz pu small pw hit).2
  have pa := d.quadratic (P ++ G) (d.base.sys.sub hy) (d.base.sys.sub hz)
  have rel := hit.le.trans (band.relative.trans (mul_le_mul_of_nonneg_right
    band.upper (pu.le.trans short)))
  have e : ((z-y)*deriv (run G) y - U P J (run G y)) * deriv (run P) (run G y) =
      (run (P ++ G) z-run J (run G y)) -
        (run (P ++ G) z-run (P ++ G) y - (z-y)*deriv (run (P ++ G)) y) := by
    rw [chain d _ _ hy,Shield.app,Shield.app,mul_comm (deriv (run P) (run G y)),
      correction,sub_mul,div_mul_cancel₀ _ (norm_pos_iff.mp pos)]
    ring
  apply le_of_mul_le_mul_right _ pos
  rw [←norm_mul,e]
  have rel' : ‖run (P ++ G) z - run J (run G y)‖ ≤ M * ‖deriv (run (P ++ G)) y‖ * u * δ := by
    rw [Shield.app,←dist_eq_norm,dist_comm]
    exact rel
  refine (norm_sub_le _ _).trans ((add_le_add rel' pa).trans ?_)
  have error : dist z y ^ 2 ≤ (footprint d.data.maximum M)^2*u*δ := by
    refine (pow_le_pow_left₀ dist_nonneg close 2).trans ?_
    rw [mul_pow,sq u,← mul_assoc]
    exact mul_le_mul_of_nonneg_left short (by positivity)
  calc
    _ ≤ M*‖deriv (run (P ++ G)) y‖*u*δ +
        d.data.loss*((footprint d.data.maximum M)^2*u*δ)*‖deriv (run (P ++ G)) y‖ := by
      gcongr
    _ = _ := by rw [chain d _ _ hy,norm_mul,residue];ring

end Lens

end CutOverlaps.History.Sets
