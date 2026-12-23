import CutOverlaps.ClockPacketPoint

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

/-- If the excess at every split of ratio 1:B were large,
averaging down the finite splitting tree would force a negative value.
The proof uses no limiting entropy profile. -/
theorem split_depth {H : ℕ → ℝ} (hn : ∀ j, 0 ≤ H j) {B : ℕ} (hb : 1 ≤ B)
    (x : ℝ) (d m : ℕ)
    (fail : ∀ j, m ≤ j → j ≤ (B+1)^d * m →
      H j + H (B*j) + x*j ≤ H ((B+1)*j)) :
    d * x * (((B+1)^d * m : ℕ) : ℝ) ≤ ((B:ℝ)+1) * H ((B+1)^d * m) := by
  induction d generalizing m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (hn _)
  | succ d ih =>
    let j := (B+1)^d * m
    have same : (B+1)^(d+1) * m = (B+1)*j := by unfold j; ring
    have second : (B+1)^d * (B*m) = B*j := by unfold j; ring
    have mid : j ≤ (B+1)^(d+1) * m := same.symm ▸ Nat.le_mul_of_pos_left _ (by omega)
    have right : B*j ≤ (B+1)^(d+1) * m := by rw [same]; exact Nat.mul_le_mul_right _ (by omega)
    have large : m ≤ j := Nat.le_mul_of_pos_left _ (by positivity)
    have grow := fail j large mid
    have left := ih m (fun z a b => fail z a (b.trans mid))
    have other := ih (B*m) (fun z a b => fail z
      ((Nat.le_mul_of_pos_left _ hb).trans a) (b.trans (second.le.trans right)))
    rw [second] at other
    rw [same]
    change d * x * (j:ℝ) ≤ ((B:ℝ)+1) * H j at left
    push_cast
    push_cast at other
    have both := mul_le_mul_of_nonneg_left grow (show 0 ≤ (B:ℝ)+1 by positivity)
    linarith only [left,other,both]

theorem scale_choice {B : ℕ} (hb : 1 ≤ B) {C ε : ℝ} (pe : 0 < ε) {m : ℕ} (pm : 0 < m) :
    ∃ J : ℕ, ∀ (H : ℕ → ℝ) (n : ℝ), 0 < n → (∀ j, 0 ≤ H j) →
      (∀ j, m ≤ j → H j ≤ C*j*n) →
      ∃ j, m ≤ j ∧ j ≤ J ∧ H ((B+1)*j) ≤ H j + H (B*j) + ε*j*n := by
  obtain ⟨d,hd⟩ := exists_nat_gt (((B:ℝ)+1) * C / ε)
  let J := (B+1)^d*m
  refine ⟨J,fun H n pn nn cap => ?_⟩
  by_contra! bad
  have lower := split_depth nn hb (ε*n) d m fun j a b =>
    le_trans (by ring_nf; exact le_rfl) (bad j a b).le
  have hJ : m ≤ J := Nat.le_mul_of_pos_left _ (by positivity)
  have top := lower.trans (mul_le_mul_of_nonneg_left (cap J hJ) (by positivity))
  have pJ : (0:ℝ) < J := by exact_mod_cast pm.trans_le hJ
  have strict := mul_lt_mul_of_pos_right ((div_lt_iff₀ pe).mp hd) (mul_pos pJ pn)
  change d * (ε*n) * (J:ℝ) ≤ ((B:ℝ)+1) * (C*J*n) at top
  linarith only [strict,top]

end DistinctPressure.PacketGain.Clock
