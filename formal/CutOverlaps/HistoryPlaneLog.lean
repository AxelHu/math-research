import CutOverlaps.HistoryPlaneSignal
import CutOverlaps.PairCurveMetric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! A centered analytic branch with uniform Lipschitz control for
logarithmic derivatives of arbitrary words, even when their principal
arguments cross the cut. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

def localLog (F : ℂ → ℂ) (o z : ℂ) := Complex.log (F z / F o)

theorem localLog_at (an : AnalyticAt ℂ F o) (nz : F o ≠ 0) :
    AnalyticAt ℂ (localLog F o) o :=
  (show AnalyticAt ℂ (fun z => F z / F o) o from an.div_const).clog (by simp [div_self nz])

theorem localLog_deriv (an : AnalyticAt ℂ F o) (nz : F o ≠ 0) (diff : deriv F o ≠ 0) :
    deriv (localLog F o) o ≠ 0 := by
  have rule := (an.differentiableAt.hasDerivAt.div_const (F o)).clog
    (by simp [div_self nz])
  exact rule.deriv.trans_ne (by simpa [div_self nz] using div_ne_zero diff nz)

theorem localLog_exp (nz : F z ≠ 0) (no : F o ≠ 0) :
    Complex.exp (localLog F o z) = F z / F o := Complex.exp_log (div_ne_zero nz no)

theorem localLog_zero (no : F o ≠ 0) : localLog F o o = 0 := by
  simp [localLog,div_self no]

variable [Nonempty A] (d : Distortion.Data f K)

theorem relative (W : Word A m) (ho : o ∈ K) (hx : x ∈ K) (hy : y ∈ K) :
    dist (deriv (product f W) x / deriv (product f W) o)
      (deriv (product f W) y / deriv (product f W) o) ≤
      d.loss * d.maximum * dist x y := by
  have error := (d.derivatives m (extend W) hy hx).error
  have upper := (d.derivatives m (extend W) ho hy).upper
  rw [dist_eq_norm,← sub_div,norm_div,div_le_iff₀ (Curve.positive d W ho)]
  exact (error.trans (mul_le_mul_of_nonneg_left upper (mul_nonneg d.loss_nn dist_nonneg))).trans_eq
    (by unfold product; ring)

include d in
theorem uniform_log (smooth : ∀ i, AnalyticOnNhd ℂ (f i) Δ)
    (maps : ∀ i, MapsTo (f i) Δ Δ) (sub : K ⊆ Δ) (ho : o ∈ K) :
    ∃ U ∈ 𝓝 o, ∃ C : ℝ, 0 ≤ C ∧ ∀ {m} (W : Word A m),
      AnalyticOnNhd ℂ (localLog (deriv (product f W)) o) (K ∩ U) ∧
      ∀ x ∈ K ∩ U, ∀ y ∈ K ∩ U,
        dist (localLog (deriv (product f W)) o x) (localLog (deriv (product f W)) o y) ≤
          C * dist x y := by
  have an := analyticAt_clog Complex.one_mem_slitPlane
  obtain ⟨M,S,near,lip⟩ := an.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp (inter_mem near an.eventually_analyticAt)
  let U := {x | d.loss * d.maximum * dist x o < r}
  have mem : U ∈ 𝓝 o := by
    apply (isOpen_lt (continuous_const.mul (continuous_id.dist continuous_const))
      continuous_const).mem_nhds
    simp [hr]
  have enters {m} (W : Word A m) {x} (hx : x ∈ K ∩ U) :
      deriv (product f W) x / deriv (product f W) o ∈ S ∩ {z | AnalyticAt ℂ Complex.log z} := by
    apply ball
    have le := relative d W ho hx.1 ho
    rw [div_self (norm_pos_iff.mp (Curve.positive d W ho))] at le
    exact le.trans_lt hx.2
  refine ⟨U,mem,M * (d.loss * d.maximum),mul_nonneg M.coe_nonneg
    (mul_nonneg d.loss_nn (zero_le_one.trans d.large)),?_⟩
  intro m W
  have analytic (n : ℕ) (w : Path A) : AnalyticOnNhd ℂ (composeMaps f n w) Δ := by
    induction n with
    | zero => exact analyticOnNhd_id
    | succ n ih => exact ih.comp (smooth _) (maps _)
  refine ⟨?_,?_⟩
  · intro z hz
    let F := fun x => deriv (product f W) x / deriv (product f W) o
    have hn : AnalyticAt ℂ F z := ((analytic m (extend W)).deriv z (sub hz.1)).div_const
    have gl : AnalyticAt ℂ Complex.log (F z) := (enters W hz).2
    exact gl.comp hn
  intro x hx y hy
  rw [mul_assoc]
  exact (lip.dist_le_mul _ (enters W hx).1 _ (enters W hy).1).trans
    (mul_le_mul_of_nonneg_left (relative d W ho hx.1 hy.1) M.coe_nonneg)

end CutOverlaps.History.Plane
