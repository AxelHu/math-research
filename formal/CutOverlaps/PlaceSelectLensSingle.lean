import CutOverlaps.PlaceSelectLensRelative
import CutOverlaps.HistoryDiskGeometry
import CutOverlaps.PlaceSelectShieldAlign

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

def correction (P J : List A) (y : ℂ) : ℂ :=
  (run J y - run P y) / deriv (run P) y

structure Window (J P G : List A) (y : ℂ) (W M u δ ρ : ℝ) : Prop where
  lower : ‖deriv (run (P ++ G)) y‖ * u ≤ W * dist (run J (run G y)) (run P (run G y))
  upper : dist (run J (run G y)) (run P (run G y)) ≤ M * ‖deriv (run (P ++ G)) y‖ * u
  relative : ρ ≤ dist (run J (run G y)) (run P (run G y)) * δ

def footprint (B M : ℝ) := 2*B*M

def residue (B L M : ℝ) := M + L*(footprint B M)^2

include d

theorem chain (P G : List A) (hy : y ∈ I) :
    deriv (run (P ++ G)) y = deriv (run P) (run G y) * deriv (run G) y := by
  rw [RealMultipliers.word_append]
  exact deriv_comp _ (F.hol P _ (d.base.base (d.stays G hy))).differentiableAt
    (F.hol G _ (d.base.base hy)).differentiableAt

theorem Window.location (hy : y ∈ I) (hz : z ∈ I) (pu : 0 < u)
    (small : δ ≤ 1/2) (pw : 0 ≤ W)
    (band : Window (φ := φ) J P G y W M u δ ρ)
    (hit : dist (run J (run G y)) (run P (run G z)) < ρ) :
    u ≤ 2*W*d.data.maximum*dist z y ∧
      dist z y ≤ footprint d.data.maximum M * u := by
  have near : dist (dist (run J (run G y)) (run P (run G y)))
      (dist (run (P ++ G) z) (run (P ++ G) y)) ≤ dist (run J (run G y)) (run P (run G y)) * δ := by
    rw [Shield.app,Shield.app,Real.dist_eq]
    exact (abs_dist_sub_le _ _ _).trans (hit.le.trans band.relative)
  have h := secant_bounds (d.large _ (d.base.sys.sub hy)) pu (zero_le_one.trans d.data.large)
    pw band.lower band.upper small near
    (d.lipschitz _ (d.base.sys.sub hy) (d.base.sys.sub hz))
  exact ⟨h.2.1,h.2.2.1⟩

end Lens

end CutOverlaps.History.Sets
