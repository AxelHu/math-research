import CutOverlaps.PlaceSelectLensTaylor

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

def loss (B E L : ℝ) := B*(L+E)

def distanceFee (B E M C L W : ℝ) :=
  compareCost (residue B E M) (loss B E L) M C (2*W*B)

variable {T : ℝ}

include d

theorem localized (hy : y ∈ I) (hz : z ∈ I) (pl : 0 ≤ L) (pd : 0 ≤ δ)
    (near : dist y z ≤ δ)
    (gap : ‖(run J y - run P y) - (run J z - run P z)‖ ≤ L*δ*‖run J y - run P y‖) :
    ‖U P J y - U P J z‖ ≤ loss d.data.maximum d.data.loss L * δ * ‖U P J y‖ := by
  have h := d.derivatives P (d.base.sys.sub hy) (d.base.sys.sub hz)
  refine relative_division (norm_pos_iff.mp (d.large _ (d.base.sys.sub hy)))
    (norm_pos_iff.mp (d.large _ (d.base.sys.sub hz))) d.data.loss_nn pd h.lower ?_ gap pl
  rw [norm_sub_rev]
  have nn := d.data.loss_nn
  exact h.error.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((dist_comm z y).le.trans near) nn) (norm_nonneg _))

theorem distance_derivative (hy : y ∈ I) (hz : z ∈ I) (hw : w ∈ I)
    (pu : 0 < u) (short : u ≤ δ) (small : δ ≤ 1/2) (pw : 0 ≤ W)
    (pm : 0 ≤ M) (pl : 0 ≤ L)
    (first : Window (φ := φ) J P G y W M u δ ρ)
    (second : Window (φ := φ) J P H y W M u δ ρ)
    (hit : dist (run J (run G y)) (run P (run G z)) < ρ)
    (other : dist (run J (run H y)) (run P (run H w)) < ρ)
    (close : dist z w ≤ 2*u*δ)
    (one : ‖deriv (run G) y‖ ≤ C*T) (two : ‖deriv (run H) y‖ ≤ C*T)
    (near : dist (run G y) (run H y) ≤ δ)
    (gap : ‖(run J (run G y) - run P (run G y)) - (run J (run H y) - run P (run H y))‖ ≤
      L*δ*‖run J (run G y) - run P (run G y)‖) :
    ‖deriv (run G) y-deriv (run H) y‖ ≤
      distanceFee d.data.maximum d.data.loss M C L W * T * δ := by
  have nn := d.data.loss_nn
  have live := zero_le_one.trans d.data.large
  have far := (first.location d hy hz pu small pw hit).1
  have a := first.taylor d hy hz pu short small pw hit
  have b := second.taylor d hy hw pu short small pw other
  have c := localized d (d.stays G hy) (d.stays H hy) pl (pu.le.trans short) near gap
  refine compare_witness (pu.le.trans short) pu (by unfold residue; positivity)
    (by unfold loss; positivity) pm (by positivity) one two a b (first.height d hy) c ?_ ?_
  · rw [sub_sub_sub_cancel_right,← dist_eq_norm]
    exact close
  · rwa [← dist_eq_norm]

end Lens

end CutOverlaps.History.Sets
