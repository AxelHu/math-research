import CutOverlaps.PositiveIncrease

/-! A common fixed point forces a constant code. For injective
strict contractions and an active process this is the only way
projection entropy can vanish. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Observation

variable {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [CompactSpace X]
    [Fintype A] [Nonempty A] {f : A → Action X} (s : Presentation f K)

theorem pinned (shrink : Shrinking f) {z : X} (fixed : ∀ i, (f i).map z = z)
    (x : Path A) : s.point x = z := by
  have stays (n : ℕ) : (multiply f n x).map z = z := by
    induction n with
    | zero => rfl
    | succ n ih => rw [multiply,Action.product_apply,fixed,ih]
  by_contra ne
  obtain ⟨n,small⟩ := (shrink.uniform (dist_pos.mpr ne)).exists
  have bad := small x (s.point (shift n x)) z
  rw [stays,s.word] at bad
  exact lt_irrefl _ bad

variable [MeasurableSpace X] [MeasurableSingletonClass A]
    (meas : Measurable s.point) (p : Process A)

theorem projection_zero (shrink : Shrinking f) {z : X} (fixed : ∀ i, (f i).map z = z) :
    (s.observed meas).projection p = 0 := by
  have eq : (s.observed meas).moved 1 = s.observed meas := by
    unfold Observation.moved observed
    congr 1
    funext x
    exact (s.pinned shrink fixed _).trans (s.pinned shrink fixed _).symm
  rw [projection,eq,sub_self]

variable [BorelSpace X]

theorem projection_pos_iff (hp : p.Positive) (shrink : Shrinking f)
    (inj : ∀ i, Function.Injective (f i).map) :
    0 < (s.observed meas).projection p ↔ Avoid.Moving f := by
  refine ⟨?_,s.projection_pos meas inj p hp shrink⟩
  rintro pos ⟨z,fixed⟩
  exact pos.ne' (s.projection_zero meas p shrink fixed)

end CutOverlaps.Phase.Presentation
