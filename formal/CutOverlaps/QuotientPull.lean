import CutOverlaps.QuotientInvariant

/-! Perturbation error is measured on the difference vector
within the prefix. It is therefore paid after cancelling that
prefix's ratio, uniformly in its depth. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)
    {Q B : Endo K}

theorem pull {j k d e : ℕ} {C : ℝ} {x y : Path A}
    (inv : respects s Q) (close : ‖Q - B‖ ≤ period d)
    (big : C ≤ (2:ℝ)^e) (same : block 0 j x = block 0 j y)
    (fine : Natural.L s j y + d + e ≤ k)
    (near : dist (shadow r norm B x) (shadow r norm B y) ≤ C*period k) :
    dist (shadow r norm Q (shift j x)) (shadow r norm Q (shift j y)) ≤ 4*period d := by
  let R := multiply s j y
  let u := Natural.code r norm (shift j x) - Natural.code r norm (shift j y)
  have diff : Natural.code r norm x - Natural.code r norm y = R.act u := by
    unfold R u
    rw [split_code r norm j x,split_code r norm j y,Natural.same_translation same,
      multiply_depends s _ same,map_sub,add_sub_add_left_eq_sub]
  have su : ‖u‖ ≤ 2 :=
    (norm_sub_le _ _).trans ((add_le_add (code_bound r norm _) (code_bound r norm _)).trans_eq
      (by norm_num))
  have short : ‖R.act u‖ ≤ R.ratio * 2 := by
    rw [Layout.scaled_difference]
    exact mul_le_mul_of_nonneg_left su R.pos.le
  have perturb := (Q-B).le_opNorm (R.act u)
  rw [ContinuousLinearMap.sub_apply] at perturb
  have gap := perturb.trans (mul_le_mul close short (norm_nonneg _) (period_pos _).le)
  unfold shadow at near ⊢
  rw [dist_eq_norm,←map_sub,diff] at near
  rw [dist_eq_norm,←map_sub]
  have small : ‖B (R.act u)‖ ≤ 2*R.ratio*period d :=
    near.trans (room_for_level big fine (lower_scale j y))
  have move : ‖Q (R.act u)‖ ≤ ‖Q (R.act u) - B (R.act u)‖ + ‖B (R.act u)‖ :=
    norm_le_norm_sub_add _ _
  have price : R.ratio * ‖Q u‖ ≤ R.ratio * (4 * period d) := by
    rw [←show ‖Q (R.act u)‖ = R.ratio * ‖Q u‖ from inv.word _ _ _]
    linarith only [move,gap,small]
  exact le_of_mul_le_mul_left price R.pos

theorem read_shift (j a : ℕ) (x : Path A) :
    block 0 a (shift j x) = block j a x := by
  funext i
  simp [MobiusOverlaps.Cuts.shift,MobiusOverlaps.Cuts.block,add_comm]

theorem time_same {a : ℕ} {x y : Path A} (h : block 0 a x = block 0 a y) :
    Natural.L s a x = Natural.L s a y := by
  unfold Natural.L
  rw [multiply_depends s a h]

def narrow (Q : Endo K) (d : ℕ) {a : ℕ} (T : Finset (Word A a)) :=
  ∀ x : Path A, block 0 a x ∈ T → d ≤ Natural.L s a x →
    ∀ y : Path A, block 0 a y ∈ T → d ≤ Natural.L s a y →
      dist (shadow r norm Q x) (shadow r norm Q y) ≤ 8*period d

end CutOverlaps.Dictionary.Past.Quotient
