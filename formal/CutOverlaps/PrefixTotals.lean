import CutOverlaps.CurrentReading

/-! The unshifted partial sum agrees with the actual translation. At
an interior level its suffix has length at most a terminal mesh unit,
even for tuples outside the support of the joint law. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

theorem scaled_difference (r : RatioMark K) (z : Space K) :
    ‖r.act z‖ = r.ratio * ‖z‖ := by
  simpa only [map_zero,dist_zero_right] using r.metric z 0

theorem credit (norm : normalized s c) (l : ℕ) (z : Path A) :
    ‖Affine.point (RatioMark.linear s) c l z‖ + (multiply s l z).ratio ≤ 1 := by
  induction l generalizing z with
  | zero =>
    change ‖(0:Space K)‖ + (1:ℝ) ≤ 1
    simp
  | succ l ih =>
    rw [Nat.add_comm,Affine.split,multiply_add,Nat.cast_one]
    simp only [Affine.point,multiply,one_mul,Nat.cast_zero]
    let y := shift (1:ℤ) z
    let v := Affine.point (RatioMark.linear s) c l y
    change ‖c (z 0) + (s (z 0)).act 0 + (s (z 0)).act v‖ +
      (s (z 0)).ratio * (multiply s l y).ratio ≤ 1
    rw [map_zero,add_zero]
    have b := norm_add_le (c (z 0)) ((s (z 0)).act v)
    rw [scaled_difference] at b
    have k : ‖v‖ + (multiply s l y).ratio ≤ 1 := ih y
    linarith only [b,norm (z 0),mul_le_mul_of_nonneg_left k (s (z 0)).pos.le]

variable (x : Samples q)

theorem location_paid (norm : normalized s c) (j : Fin m) :
    ‖a.location s c q j x‖ + (a.productAt s c q (j.val+1) x).ratio ≤
      (a.productAt s c q j.val x).ratio := by
  rw [product_succ]
  let r := a.productAt s c q j.val x
  let u := Rectangle.value q j x
  change ‖r.act (Affine.point (RatioMark.linear s) c (a.len j) u)‖ +
    r.ratio*(multiply s (a.len j) u).ratio ≤ r.ratio
  rw [scaled_difference,←mul_add]
  exact mul_le_of_le_one_right r.pos.le (credit s c norm _ _)

theorem total_gap (norm : normalized s c) {i b : ℕ} (h : i ≤ b) (hm : b ≤ m) :
    dist (a.totalAt s c q i x) (a.totalAt s c q b x) + (a.productAt s c q b x).ratio ≤
      (a.productAt s c q i x).ratio := by
  induction b,h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    let j : Fin m := ⟨b,hm⟩
    have e := dist_triangle (a.totalAt s c q i x) (a.totalAt s c q b x)
      (a.totalAt s c q (b+1) x)
    have eq : dist (a.totalAt s c q b x) (a.totalAt s c q (b+1) x) =
        ‖a.location s c q j x‖ := by
      rw [show a.totalAt s c q (b+1) x = _ from a.total_succ s c q x j,dist_self_add_right]
    rw [eq] at e
    have own := a.location_paid s c q x norm j
    change ‖a.location s c q j x‖ + (a.productAt s c q (b+1) x).ratio ≤
      (a.productAt s c q b x).ratio at own
    linarith only [ih (by omega),e,own]

theorem interior_tail (norm : normalized s c) {D t : ℕ}
    (h : (a.frames s c).interior q D t x) :
    (2:ℝ)^(t+D) * dist (a.target s c q t x) (a.totalAt s c q m x) ≤ 1 := by
  obtain ⟨j,hj⟩ := interior_iff.mp h
  rw [hj.target_eq]
  let r := a.productAt s c q (j.val+1) x
  have near : dist (a.totalAt s c q (j.val+1) x) (a.totalAt s c q m x) ≤ r.ratio :=
    le_trans (le_add_of_nonneg_right (a.productAt s c q m x).pos.le)
      (a.total_gap s c q x norm j.isLt le_rfl)
  have clk : t+D+1 ≤ r.level := hj.2
  have b := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 2) clk) r.pos.le).trans r.rounded.2
  rw [pow_succ] at b
  exact (mul_le_mul_of_nonneg_left near (by positivity : 0 ≤ (2:ℝ)^(t+D))).trans
    (by linarith only [b])

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive)

theorem location_read (j : Fin m) (z : Path A) :
    a.location s c (a.laws hp) j (a.read hp z) =
      multiply (RatioMark.linear s) (a.pos j.val) z
        (Affine.point (RatioMark.linear s) c (a.len j) (shift (a.pos j.val) z)) := by
  change (before ((a.frames s c).marks (a.laws hp) (a.read hp z)) j.val).act
    (Affine.point _ _ _ (Rectangle.value _ j (a.read hp z))) = _
  rw [a.formed s c hp _ j.isLt.le,RatioMark.act_word,a.value]
  unfold Affine.point
  rw [multiply_depends (Affine.letter (RatioMark.linear s) c) _ (a.part_eq z j)]

theorem total_read (b : ℕ) (hb : b ≤ m) (z : Path A) :
    a.totalAt s c (a.laws hp) b (a.read hp z) =
      Affine.point (RatioMark.linear s) c (a.pos b) z := by
  induction b with
  | zero => rw [a.zero,totalAt]; simp [firstRows]; rfl
  | succ b ih =>
    let j : Fin m := ⟨b,hb⟩
    rw [show a.pos (b+1) = a.pos b + a.len j from a.next j,
      Affine.split,←ih (by omega),←a.location_read s c hp j z]
    exact a.total_succ s c _ _ j

end CutOverlaps.Dictionary.Layout
