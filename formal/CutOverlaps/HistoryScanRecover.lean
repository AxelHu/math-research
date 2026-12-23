import CutOverlaps.HistoryScanIncrement

/-! Reading an inner point back through the known prefix.
The cost of exceptional rows is proportional to the requested
inner resolution. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable {q : Pack A} [Fintype A] (p : Normal F K D I V i r)
    {a b u v : ℕ} {T : Set (Path q.R)} (B : Band q φ I l a b T)
include p B

theorem Band.recover {J d : ℕ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (eq : b = v+d) (u : ℕ) :
    entropy q.paths univ (Grid.moved (q.location p u) l)
      ((CutOverlaps.words q.R l).pair (q.location p (v+u))) ≤
        ((d:ℝ)+3)*2 + (1+q.paths.real Tᶜ*((J:ℝ)+u+2)*2) := by
  rw [show (d:ℝ)+3 = ((d+1:ℕ):ℝ)+2 by push_cast;ring,←Nat.cast_add]
  refine except_moved q p B.meas (Nat.succ_pos d) _ ?_ ?_
  · intro x y _
    rw [pow_add,mul_assoc,Clock.shift_period le_rfl,Nat.sub_self]
    simpa only [period,tolerance_nat,pow_zero,mul_one] using
      cap _ _ (q.point_mem p (shift l x)) (q.point_mem p (shift l y))
  intro x hx y _ h
  refine (B.far_same p hx h.1).trans ((mul_le_mul_of_nonneg_left (q.size p h.2)
    (by positivity : 0 ≤ (2:ℝ)^b)).trans_eq ?_)
  rw [eq,Nat.add_comm v d,pow_add,pow_succ,show
    (2:ℝ)^d * 2^v * (2*period (v+u)) = (2^d*2)*(2^v*period (v+u)) by ring,
    Clock.shift_period (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem Band.unread {J d : ℕ} (cap : ∀ x y, x ∈ I → y ∈ I → dist x y ≤ (2:ℝ)^J)
    (eq : b = v+d) (u : ℕ) :
    pointPrice q p u ≤
      entropy q.paths univ (q.location p (v+u)) (CutOverlaps.words q.R l) +
        (((d:ℝ)+3)*2 + (1+q.paths.real Tᶜ*((J:ℝ)+u+2)*2)) := by
  rw [←fresh_grid q p l]
  exact (Shared.signal q.paths _ _ (q.location p (v+u))).trans
    ((add_le_add (B.recover p cap eq u) le_rfl).trans_eq (add_comm _ _))


end CutOverlaps.History.Sets.Scan
