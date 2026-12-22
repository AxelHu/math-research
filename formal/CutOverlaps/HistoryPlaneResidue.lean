import CutOverlaps.HistoryPlaneLog
import CutOverlaps.HistoryPlaneReference

/-! A common word prefix makes the two outer logarithmic corrections
simultaneously small in Lipschitz norm. The estimate is uniform over
the outside product and does not cross an argument discontinuity. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

namespace Reference
open Function

variable [Nonempty A] (c : Reference f K Δ)

def residue (W : Word A m) (z : ℂ) :=
  localLog (deriv (product f W)) c.o z - localLog (deriv c.H) c.o z

theorem residue_zero (W : Word A m) : c.residue W c.o = 0 := by
  rw [residue,localLog_zero (norm_pos_iff.mp (Curve.positive c.d W c.mem)),
    localLog_zero (c.coord.regular _ c.coord.center),sub_self]

theorem residue_bounds :
    ∃ U ∈ 𝓝 c.o, ∃ C : ℝ, 0 < C ∧ ∀ {m} (W : Word A m),
      AnalyticOnNhd ℂ (c.residue W) (K ∩ U) ∧
      ∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U, dist (c.residue W x) (c.residue W y) ≤ C * dist x y := by
  obtain ⟨U,hu,B,hb,common⟩ := uniform_log c.d (fun i => (c.family.letter i).hol)
    (fun i => (c.family.letter i).maps) c.sub c.mem
  have logH := localLog_at (c.coord.analytic.deriv _ c.coord.center)
    (c.coord.regular _ c.coord.center)
  obtain ⟨M,S,near,lip⟩ := logH.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  let V := U ∩ S ∩ {x | AnalyticAt ℂ (localLog (deriv c.H) c.o) x}
  refine ⟨V,inter_mem (inter_mem hu near) logH.eventually_analyticAt,B+M+1,by positivity,?_⟩
  intro m W
  obtain ⟨an,bd⟩ := common W
  refine ⟨fun x hx => (an x ⟨hx.1,hx.2.1.1⟩).sub hx.2.2,?_⟩
  intro x hx y hy
  have first := bd x ⟨hx.1,hx.2.1.1⟩ y ⟨hy.1,hy.2.1.1⟩
  have second := lip.dist_le_mul _ hx.2.1.2 _ hy.2.1.2
  rw [residue,residue,dist_eq_norm,sub_sub_sub_comm]
  rw [dist_eq_norm] at first second
  exact (norm_sub_le _ _).trans ((add_le_add first second).trans (by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg))

theorem center_shrink {U : Set ℂ} (hu : U ∈ 𝓝 c.o) :
    ∀ᶠ n : ℕ in atTop, MapsTo ((f c.i)^[n]) K (K ∩ U) := by
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hu
  have tiny := (tendsto_pow_atTop_nhds_zero_of_lt_one c.d.small.1.le c.d.small.2).mul_const
    (diam K)
  rw [zero_mul] at tiny
  filter_upwards [tiny.eventually (gt_mem_nhds hr)] with n small
  intro x hx
  have le := Curve.cylinder_bound c.d (fun _ : Fin n => c.i) hx c.mem
  rw [product_repeat,iterate_fixed c.fixed] at le
  exact ⟨(c.d.forward c.i).iterate n hx,ball (le.trans_lt small)⟩

theorem small_residue {ε : ℝ} (pos : 0 < ε) :
    ∃ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ {m} (W : Word A m) (j : A),
      AnalyticOnNhd ℂ (c.residue W ∘ c.arm n j) K ∧
      (∀ x ∈ K, ‖c.residue W (c.arm n j x)‖ ≤ B) ∧
      ∀ x ∈ K, ∀ y ∈ K, dist (c.residue W (c.arm n j x)) (c.residue W (c.arm n j y)) ≤
        ε * dist x y := by
  obtain ⟨U,hu,C,hC,common⟩ := c.residue_bounds
  have tiny := (tendsto_pow_atTop_nhds_zero_of_lt_one c.d.small.1.le c.d.small.2).const_mul C
  rw [mul_zero] at tiny
  obtain ⟨n,shrink,small⟩ := ((c.center_shrink hu).and (tiny.eventually (gt_mem_nhds pos))).exists
  refine ⟨n,C * diam K,mul_nonneg hC.le diam_nonneg,?_⟩
  intro m W j
  obtain ⟨an,bd⟩ := common W
  have into : MapsTo (c.arm n j) K (K ∩ U) := shrink.comp (c.d.forward j)
  refine ⟨an.comp ((c.analytic n j).mono c.sub) into,?_,?_⟩
  · intro x hx
    have h := bd _ (into hx) _ ⟨c.mem,mem_of_mem_nhds hu⟩
    rw [c.residue_zero,dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem c.d.compact.isBounded (into hx).1 c.mem) hC.le)
  intro x hx y hy
  have near := Curve.contracts c.d (fun _ : Fin n => c.i) (c.d.forward j hx) (c.d.forward j hy)
  rw [product_repeat] at near
  apply (bd _ (into hx) _ (into hy)).trans
  refine (mul_le_mul_of_nonneg_left near hC.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul small.le ((c.d.step j y hy x hx).contracts.trans
    (mul_le_of_le_one_left dist_nonneg c.d.small.2.le)) dist_nonneg pos.le

end Reference

end CutOverlaps.History.Plane
