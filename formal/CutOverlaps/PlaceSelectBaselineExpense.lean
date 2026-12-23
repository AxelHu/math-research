import CutOverlaps.PlaceSelectBaselinePrior
import CutOverlaps.HistoryStageLoad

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

variable {M : ℕ} (W : Plan φ I M) (Q : Slotted W.S)

open Cells Dictionary

omit [Fintype A] in
theorem old_cap (q : Pack A) {Y : Type*} (u : Word q.R m → Y) :
    0 ≤ Dictionary.price (q.roll m) u ∧ Dictionary.price (q.roll m) u ≤ Cylinder.count q.R * m := by
  refine ⟨entropy_nonneg _ MeasurableSet.univ _ _,?_⟩
  have fine : (label (id : Word q.R m → Word q.R m)).refines (label u) :=
    fun _ _ eq => congrArg u (show _ = _ from eq)
  exact (Shared.monotone (q.roll m) fine (blank _)).trans
    ((Route.choices (q.roll m) id).trans_eq (Cylinder.count_word _ _))

theorem target_cap (u : ↥(level F n) → ↥(level F n)) :
    0 ≤ CollisionSum.entropy (p.mass n) u ∧
      CollisionSum.entropy (p.mass n) u ≤ Cylinder.count A * n := by
  letI : Nonempty A := ⟨i⟩
  letI : Nonempty ↥(level F n) := (level_nonempty F n).to_subtype
  letI : MeasurableSpace ↥(level F n) := ⊤
  letI : MeasurableSingletonClass ↥(level F n) := ⟨fun _ => trivial⟩
  rw [← price_on_support (p.sampler n) id (p.singleton) u]
  refine ⟨entropy_nonneg _ MeasurableSet.univ _ _,(Route.choices _ _).trans ?_⟩
  have high := Real.log_le_log (by positivity : 0 < (Fintype.card ↥(level F n):ℝ))
    (show (Fintype.card ↥(level F n):ℝ) ≤ (Fintype.card A:ℝ)^n by exact_mod_cast level_size F n)
  rw [Real.log_pow] at high
  exact (div_le_div_of_nonneg_right high Pressure.log_two_pos.le).trans_eq
    (by unfold Cylinder.count; ring)

variable (a : Target φ I M n ↥(level F n)) (w : List A)

def expense (t : ℕ) :=
  CollisionSum.entropy (p.mass n) (a.tag t) +
    Dictionary.price (Q.q.roll (repeats p W Q n)) (Q.q.oldTag p w t)

theorem expense_bound (t : ℕ) (high : Q.slots ≤ n) :
    0 ≤ expense p W Q a w t ∧ expense p W Q a w t ≤
      (Cylinder.count A + Cylinder.count Q.q.R * (W.b+1:ℝ)) * n := by
  obtain ⟨left,cap⟩ := target_cap p (a.tag t)
  obtain ⟨right,bound⟩ := old_cap (m := repeats p W Q n) Q.q (Q.q.oldTag p w t)
  refine ⟨add_nonneg left right,?_⟩
  rw [add_mul,mul_assoc]
  exact add_le_add cap (bound.trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast repeats_bound p W Q high) (Cylinder.count_positive _)))

end Shield

end CutOverlaps.History.Sets
