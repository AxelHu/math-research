import CutOverlaps.PlaceSelectBaselineLabels
import CutOverlaps.PacketGainBaseSelection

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

abbrev repeats (n : ℕ) := (Q.stats p).copies W.b n

theorem repeats_bound (high : Q.slots ≤ n) : repeats p W Q n ≤ (W.b+1)*n := by
  have cap := (Q.stats p).slots_upper (Nat.cast_nonneg W.b) high
  have bound := Nat.le_mul_of_pos_right (repeats p W Q n) Q.pos
  apply bound.trans
  exact_mod_cast cap

theorem repeats_grow : Tendsto (repeats p W Q) atTop atTop :=
  copies_top _ (Nat.cast_pos.mpr W.many)

/-- The common final word may vary arbitrarily with the sample size.
Its value at zero serves as anchor for the old row. -/
theorem old_gain :
    ∃ start : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      let m := repeats p W Q n
      ∀ c ≥ start, ∀ w : List A, m * Q.q.limit p ≤
        Dictionary.price (Q.q.roll m) (Q.q.oldTag p w (c*n)) + ε*n := by
  obtain ⟨C,fast⟩ := exists_nat_gt (Q.q.chi φ)
  refine ⟨C*(W.b+1),?_⟩
  intro ε pos
  have tol : 0 < ε/((W.b:ℝ)+1) := by positivity
  filter_upwards [(repeats_grow p W Q).eventually (Pack.recover_price.{0,_} Q.q p fast tol),
    eventually_ge_atTop Q.slots] with n info full
  intro m c hc w
  have large : C*m ≤ c*n := calc
    C*m ≤ C*((W.b+1)*n) := Nat.mul_le_mul_left _ (repeats_bound p W Q full)
    _ ≤ c*n := (Nat.mul_assoc _ _ _).symm.le.trans (Nat.mul_le_mul_right _ hc)
  have tail := Layout.keep p w (interior_subset p.room)
  refine (info _ tail (Q.q.oldTag p w (c*n)) ?_).trans
    (add_le_add le_rfl (copies_error (Q.stats p) (Nat.cast_pos.mpr W.many) pos full))
  intro x y eq
  have h := Q.q.old_near p w eq (interior_subset p.room)
  rw [app,app] at h
  exact h.trans (TestGeometry.mesh_mono large)

end Shield

end CutOverlaps.History.Sets
