import CutOverlaps.PaceChoice

/-! Uniform bounds for the clock, endpoints and divergence on an
actual offset table. The constants hold before averaging the offsets. -/

noncomputable section
open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} (r : ClockRange s)

def timeFactor := 8*(r.hi+1)

theorem schedule_time {n m : ℕ} (pn : 0 < n) (pm : 0 < m) :
    (r.horizon (8*n*m):ℝ) ≤ timeFactor r * (m*(n:ℝ)) := by
  have b : (1:ℝ) ≤ m*(n:ℝ) := by exact_mod_cast Nat.mul_pos pm pn
  apply (r.upper_bound _).trans
  unfold timeFactor
  push_cast
  linarith only [b]

theorem schedule_buffer (D : ℕ) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m →
      Frames.buffer (6*m) D ≤ τ*(m*(n:ℝ)) := by
  filter_upwards [eventually_ge_atTop ⌈8*D/τ⌉₊] with n hn m hm
  have h : 8*(D:ℝ) ≤ n*τ := (div_le_iff₀ ht).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have large : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold Frames.buffer
  push_cast
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right large (Nat.cast_nonneg D)]

open Lags
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (hp : p.Positive)

theorem schedule_excess {D : ℕ} (pos : 0 < D) {τ : ℝ} (ht : 0 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ pm : 0 < m, ∀ u : Draws.Space n m,
      let a := Divide.layout u pm
      D*Frames.excess (a.laws hp) (a.joint hp) ≤ τ*(m*(n:ℝ)) := by
  let B := 8*(D:ℝ)*Real.log 2
  have bp : 0 < B := mul_pos (by positivity) log_two_pos
  filter_upwards [Layout.uniform hp (div_pos ht bp)] with n un m pm u
  have h := (un (Divide.layout u pm) ((by omega : n ≤ 8*n).trans
    (Nat.le_mul_of_pos_right _ pm))).2
  have e := mul_le_mul_of_nonneg_left h
    (mul_nonneg (Nat.cast_nonneg D) log_two_pos.le)
  dsimp only
  rw [Frames.excess,←mul_assoc]
  refine e.trans_eq ?_
  have v := mul_div_cancel₀ τ bp.ne'
  change B*(τ/B) = τ at v
  push_cast
  unfold B at v ⊢
  linarith only [congrArg (fun z => z * (m*(n:ℝ))) v]

end CutOverlaps.Dictionary
