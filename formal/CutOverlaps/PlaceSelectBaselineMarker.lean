import CutOverlaps.PlaceSelectBaselineFixed
import CutOverlaps.HistoryDiskWindow

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Shield
open DistinctPressure DistinctPressure.PacketGain

variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] (p : Normal F K D I V i r)


def front (w : List A) (hn : 0 < n) : Target φ I (Fintype.card A) n ↥(level F n) :=
  letI : Nonempty A := ⟨i⟩
  anchored p (whole p n hn) w

variable (W : Plan φ I (Fintype.card A)) (Q : Slotted W.S) {c E : ℕ}

/-- A common recovery exponent for both outer and old labels. Its value
does not depend on the subsequently chosen marker alphabet. -/
def stamp (c : ℕ) := c + Fintype.card A + Fintype.card Q.q.R * (W.b+1)

theorem stable_labels (w : List A) (hn : 0 < n) (full : Q.slots ≤ n)
    (high : stamp W Q c ≤ E) :
    Disks.Stable φ I w (spelling F) ((front p w hn).tag (c*n)) (E*n) ∧
    Disks.Stable φ I w (Q.q.row (k := repeats p W Q n)) (Q.q.oldTag p w (c*n)) (E*n) := by
  letI : Nonempty A := ⟨i⟩
  have h := Nat.mul_le_mul_right n high
  unfold stamp at h
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc] at h
  constructor
  · intro x y same
    exact (front p w hn).front_edge Fintype.card_pos (Nat.le_add_right _ _ |>.trans h) same
  intro x y same
  have bound := Nat.mul_le_mul_left (Fintype.card Q.q.R) (repeats_bound p W Q full)
  exact Q.q.old_edge p w (E := E*n) (by omega) same

theorem large_first (high : c ≤ n) : c*n ≤ depth (Layout.first n / 8) :=
  Nat.cast_le.mp ((scale_room high).trans (depth_ge _))

end Shield

end CutOverlaps.History.Sets
