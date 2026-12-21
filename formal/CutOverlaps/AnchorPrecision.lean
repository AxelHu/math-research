import CutOverlaps.AnchorRates

/-! The literal spelling is used on exceptional rows. All other
rows use two grid coordinates and the common suffix. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

omit [Fintype K] [MeasurableSpace A] [Fintype A] [Nonempty A]
  [MeasurableSingletonClass A] [CompactSpace I] in
theorem rate_bound {ν c a l : ℝ} (pos : 0 < ν) (decay : d.ρ ≤ tolerance ν)
    (nn : 0 ≤ c) (gap : c < l*ν+a) :
    ∀ᶠ n : ℕ in atTop,
      curvature d * d.ρ^(Signal.linearLevel l n) * tolerance (a*n) ≤
        period (Signal.linearLevel c n) := by
  filter_upwards [pay_inside gap nn (curvature d)] with n high
  let m := Signal.linearLevel l n
  have short : d.ρ^m ≤ tolerance (l*ν*n) := by
    refine (pow_le_pow_left₀ d.small.1.le decay m).trans ?_
    rw [←tolerance_power]
    apply tolerance_anti
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Signal.lower l n) pos.le
  rw [add_mul,Grid.tolerance_add,←mul_assoc] at high
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left short (curvature_nn d))
    (tolerance_pos _).le).trans high

def code (u v : Path A) (a : ℝ) (n k m L : ℕ) :=
  report s.coding (tame_stable g (s.point u) a n) k m L u v

theorem accurate {u v : Path A} (sep : (s.point v:𝕜) ≠ s.point u)
    {a δ : ℝ} {k m L n : ℕ} (len : k+m=n)
    (affine : curvature d * d.ρ^m * tolerance (a*n) ≤ period L)
    (small : (3+4*amplification d (s.point u) (s.point v))*(2*period L) ≤ δ) :
    Accurate r.inner n (code s u v a n k m L) δ := by
  subst n
  have pos : 0 ≤ δ :=
    (mul_nonneg (add_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (amplification_nn d _ _)))
      (mul_nonneg zero_le_two (period_pos L).le)).trans small
  intro x y hit
  by_cases hy : y ∈ tame g (s.point u) a (k+m)
  · have hx := (emergency_good _ hy).mp hit.1.1
    have nn := mul_nonneg (curvature_nn d) (pow_nonneg d.small.1.le m)
    have pay := affine.trans (le_mul_of_one_le_left (period_pos _).le
      (by norm_num : (1:ℝ) ≤ 2))
    rw [r.close _ _ _ pos]
    intro z hz
    exact (pair d (s.point u).property (s.point v).property sep
      (k := k) (m := m) (x := x) (y := y) hit.1.2
      (anchor_accuracy s hit.2.1) (anchor_accuracy s hit.2.2)
      ((mul_le_mul_of_nonneg_left hx nn).trans pay)
      ((mul_le_mul_of_nonneg_left hy nn).trans pay) z hz).trans small
  have same := emergency_bad _ hy hit.1.1
  rw [multiply_depends r.inner (k+m) same, dist_self]
  exact pos

end CutOverlaps.Anchor
