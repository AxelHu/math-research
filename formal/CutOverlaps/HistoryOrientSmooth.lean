import CutOverlaps.HistoryOrientTransfer

/-! A uniform radius for all centering points and all finite words.
The logarithm is evaluated at a derivative quotient near one. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

theorem on_set (d : Disks.Ground F K D I V i r) (hz : z ∈ K) : z ∈ V :=
  d.base.sys.sub (interior_subset (d.base.sub hz))

include d in
theorem maps (U : List A) (hz : z ∈ K) : W U z ∈ K :=
  invariant_word d.base.core.forward U hz

include d in
theorem nonzero (U : List A) (hz : z ∈ K) : deriv (W U) z ≠ 0 :=
  norm_pos_iff.mp (d.large U (on_set d hz))

include d in
theorem chain (U B : List A) (hz : z ∈ K) :
    deriv (W (U ++ B)) z = deriv (W U) (W B z) * deriv (W B) z := by
  rw [word_append]
  exact deriv_comp _ (F.hol U _ (d.base.core.sub (maps d B hz))).differentiableAt
    (F.hol B _ (d.base.core.sub hz)).differentiableAt

def Smooth (φ : A → ℂ → ℂ) (K : Set ℂ) (N : ℕ) (C : ℝ) :=
  ∀ U : List A, ∀ z ∈ K, ∀ w ∈ K, dist z w ≤ period N →
    ‖Plane.localLog (deriv (RealMultipliers.word φ U)) w z‖ ≤ C * period N

include d in
theorem smooth : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, Smooth φ K n C := by
  have an := analyticAt_clog Complex.one_mem_slitPlane
  obtain ⟨M,S,near,lip⟩ := an.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨ρ,pr,ball⟩ := Metric.mem_nhds_iff.mp near
  have tend : Tendsto (fun n => d.data.loss*period n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Ball.periods_zero.const_mul d.data.loss
  refine ⟨M*d.data.loss,mul_nonneg M.coe_nonneg d.data.loss_nn,?_⟩
  filter_upwards [tend.eventually (gt_mem_nhds pr)] with n small
  intro U z hz w hw close
  let f := deriv (W U)
  have nz : f w ≠ 0 := nonzero d U hw
  have fit : dist (f z / f w) 1 ≤ d.data.loss*period n := by
    rw [dist_eq_norm,div_sub_one nz,norm_div,div_le_iff₀ (norm_pos_iff.mpr nz)]
    exact (d.derivatives U (on_set d hw) (on_set d hz)).error.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left close d.data.loss_nn)
        (norm_nonneg _))
  have l := lip.dist_le_mul _ (ball (mem_ball.mpr (fit.trans_lt small)))
    _ (mem_of_mem_nhds near)
  rw [Complex.log_one,dist_zero_right] at l
  rw [mul_assoc]
  exact l.trans (mul_le_mul_of_nonneg_left fit M.coe_nonneg)

include d in
theorem move {u : ℂ} (U : List A) (hz : z ∈ K) (hw : w ∈ K)
    (rep : Represents D u (deriv (W U) w)) :
    Represents D (u + Plane.localLog (deriv (W U)) w z) (deriv (W U) z) := by
  have e := Plane.localLog_exp (F := deriv (W U)) (nonzero d U hz) (nonzero d U hw)
  have h := rep.add (Represents.of_eq e)
  rwa [mul_div_cancel₀ _ (nonzero d U hw)] at h

end CutOverlaps.History.Oriented
