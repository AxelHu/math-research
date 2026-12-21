import CutOverlaps.QuotientLower

/-! An invariant transverse reading and an arbitrary nearby
linear reading. The only invariance needed is that each letter
scales the transverse seminorm by its genuine ratio. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

abbrev Endo (K : Type*) [Fintype K] := Space K →L[ℝ] Space K

def respects (s : A → RatioMark K) (Q : Endo K) :=
  ∀ a x, ‖Q ((s a).act x)‖ = (s a).ratio * ‖Q x‖

def shadow (Q : Endo K) (x : Path A) := Q (Natural.code r norm x)

variable {Q B : Endo K}

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem respects.word (inv : respects s Q) (n : ℕ) (x : Path A) (v : Space K) :
    ‖Q ((multiply s n x).act v)‖ = (multiply s n x).ratio * ‖Q v‖ := by
  induction n generalizing v with
  | zero =>
    change ‖Q v‖ = 1 * ‖Q v‖
    rw [one_mul]
  | succ n ih =>
    change ‖Q ((multiply s n x).act ((s (x n)).act v))‖ =
      ((multiply s n x).ratio * (s (x n)).ratio) * ‖Q v‖
    rw [ih,inv,mul_assoc]

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem shadow_close (cpt : ‖Q‖ ≤ 1) (x y : Path A) :
    dist (shadow r norm Q x) (shadow r norm Q y) ≤
      dist (Natural.code r norm x) (Natural.code r norm y) := by
  unfold shadow
  rw [dist_eq_norm,dist_eq_norm,←map_sub]
  exact (Q.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) cpt)

omit [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem cylinder_close (cpt : ‖Q‖ ≤ 1) {a d : ℕ} {x y : Path A}
    (spell : block 0 a x = block 0 a y)
    (time : d ≤ Natural.L s a x) :
    dist (shadow r norm Q x) (shadow r norm Q y) ≤ 2*period d := by
  have e : Natural.L s a y = Natural.L s a x := by
    unfold Natural.L
    rw [multiply_depends s a spell]
  have small : period (Natural.L s a x) ≤ period d :=
    tolerance_anti (Nat.cast_le.mpr time)
  have b := Natural.error r norm x a
  have f := Natural.error r norm y a
  rw [Natural.same_translation spell] at b
  rw [e] at f
  refine (shadow_close r norm cpt x y).trans ((dist_triangle _ (Natural.B s c a y) _).trans ?_)
  rw [dist_comm (Natural.B s c a y)]
  linarith only [b,f,small]

theorem room_for_level {n d k e : ℕ} {C t : ℝ} (big : C ≤ (2:ℝ)^e)
    (long : n+d+e ≤ k) (floor : 1 ≤ (2:ℝ)^(n+1)*t) :
    C*period k ≤ 2*t*period d := by
  have pos : 0 < t := pos_of_mul_pos_right (zero_lt_one.trans_le floor) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^k by positivity)
  rw [mul_left_comm,TestGeometry.cancel_period,mul_one]
  have room := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) long)
    (show 0 ≤ 2*t*period d from mul_nonneg (by positivity) (period_pos d).le)
  refine big.trans (le_trans ?_ room)
  rw [pow_add,pow_add]
  rw [pow_succ] at floor
  calc
    _ ≤ ((2:ℝ)^n * 2 * t) * (2:ℝ)^e := le_mul_of_one_le_left (by positivity) floor
    _ = _ := by
      calc
        _ = ((2:ℝ)^n * 2 * t) * (2:ℝ)^e * ((2:ℝ)^d * period d) := by
          rw [TestGeometry.cancel_period,mul_one]
        _ = _ := by ring

end CutOverlaps.Dictionary.Past.Quotient
