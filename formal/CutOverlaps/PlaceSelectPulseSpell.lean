import CutOverlaps.HistoryVarConnected
import CutOverlaps.PlaceSelectSplitNet
import CutOverlaps.HistoryStageDraw
import CutOverlaps.HistorySetsPlane

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Variation
open Sim Tail Module DistinctPressure.Pressure.Covers

variable {B : Type*} [NeZero n]
    {V : Submodule ℝ ℂ} {q : Frame A}

namespace Pulse

def digit (n : ℕ) [NeZero n] (z : ℤ) : Fin n :=
  ⟨(z%n).toNat,by
    have := Int.emod_lt_of_pos z (Int.natCast_pos.mpr (NeZero.pos n))
    have := NeZero.pos n
    omega⟩

variable (W : B → Word A n)

def spell (w : Path B) : Path A :=
  fun z => W (w (z / n)) (digit n z)

def atTime (j : ℕ) (w : Path B) := shift j (spell W w)

def lay (p : Fin n × Path B) := atTime W p.1 p.2

theorem spelling (w : Path B) (u : Fin n) :
    spell W w u = W (w 0) u := by
  have low : (u.val:ℤ) < n := by exact_mod_cast u.isLt
  have e : digit n (u:ℤ) = u := Fin.ext (by
    simp only [digit,Int.emod_eq_of_lt (Int.natCast_nonneg _) low,Int.toNat_natCast])
  rw [spell,Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) low,e]

theorem first (w : Path B) : block 0 n (spell W w) = W (w 0) := by
  funext u
  simpa only [block,Nat.cast_zero,zero_add] using spelling W w u

theorem next_word (w : Path B) : atTime W n w = spell W (shift 1 w) := by
  funext z
  have e : digit n (z+n) = digit n z := Fin.ext (by simp [digit])
  change W (w ((z+n)/n)) (digit n (z+n)) = W (w (z/n+1)) (digit n z)
  rw [Int.add_ediv_of_dvd_right (dvd_refl (n:ℤ)),Int.ediv_self (by exact_mod_cast NeZero.ne n),e]

theorem step (w : Path B) (j : ℕ) : shift 1 (atTime W j w) = atTime W (j+1) w := by
  simp only [atTime,Nat.cast_add,Nat.cast_one,shift_add,Function.comp_apply]

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]

theorem meas_spell : Measurable (spell W) :=
  measurable_pi_lambda _ fun z =>
    (measurable_of_finite (fun b => W b (digit n z))).comp (measurable_pi_apply _)

theorem meas_at (j : ℕ) : Measurable (atTime W j) :=
  (measurable_shift _).comp (meas_spell W)

theorem meas_lay : Measurable (lay W) := by
  exact measurable_from_prod_countable_right fun j => meas_at W j

end Pulse
end Variation

end CutOverlaps.History.Sets
