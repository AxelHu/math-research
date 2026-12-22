import CutOverlaps.HistoryPlaneLog
import CutOverlaps.PlaneGainHypothesis

/-! A branch-free certificate for a logarithm at controlled distance.
It composes by addition before the final return to principal arguments. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open GroupGain Phase
variable [Nonempty A] {q : Step.Planar f K} {L : Bool → Word A l} {b : ℕ}
    {B C δ ε : ℝ}

def Nearby (z w : ℂ) (ε : ℝ) := ∃ x : ℂ, Complex.exp x = z ∧ dist x w ≤ ε

theorem Nearby.mul {u v : ℂ} (one : Nearby x y δ) (two : Nearby u v ε) :
    Nearby (x*u) (y+v) (δ+ε) := by
  obtain ⟨a,ha,da⟩ := one
  obtain ⟨b,hb,db⟩ := two
  exact ⟨a+b,by rw [Complex.exp_add,ha,hb],(dist_add_add_le _ _ _ _).trans (add_le_add da db)⟩

def phase (f : A → ℂ → ℂ) (W : Word A m) (x : ℂ) := Complex.log (deriv (product f W) x)

variable (d : Distortion.Data f K)

include d in
theorem phase_exp (W : Word A m) (hx : x ∈ K) :
    Complex.exp (phase f W x) = deriv (product f W) x :=
  Complex.exp_log (norm_pos_iff.mp (Curve.positive d W hx))

theorem phase_im (f : A → ℂ → ℂ) (W : Word A m) (x : ℂ) :
    |(phase f W x).im| ≤ Real.pi := by
  rw [phase,Complex.log_im]
  exact Complex.abs_arg_le_pi _

def LogBound (d : Distortion.Data f K) (C δ : ℝ) : Prop :=
  ∀ {b m} (W : Word A m) {x y : ℂ}, x ∈ K → y ∈ K → Curve.radius d b ≤ δ →
    dist x y ≤ Curve.radius d b → ∀ u, Complex.exp u = deriv (product f W) y →
      Nearby (deriv (product f W) x) u (C * Curve.radius d b)

theorem log_bound : ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ LogBound d C δ := by
  have analytic := analyticAt_clog Complex.one_mem_slitPlane
  obtain ⟨M,S,near,lip⟩ := analytic.hasStrictDerivAt.hasStrictFDerivAt.exists_lipschitzOnWith
  obtain ⟨r,hr,cover⟩ := Metric.mem_nhds_iff.mp near
  let D := d.loss * d.maximum + 1
  have nn := mul_nonneg d.loss_nn (zero_le_one.trans d.large)
  have ld : d.loss * d.maximum ≤ D := le_add_of_nonneg_right zero_le_one
  have pd : 0 < D := add_pos_of_nonneg_of_pos nn zero_lt_one
  refine ⟨(M+1)*D,(r/2)/D,by positivity,by positivity,?_⟩
  intro b m W x y hx hy small close u exp
  have nr := norm_pos_iff.mp (Curve.positive d W hy)
  have nx := norm_pos_iff.mp (Curve.positive d W hx)
  have near' := relative d W hy hx hy
  rw [div_self nr] at near'
  have le := near'.trans (mul_le_mul ld close dist_nonneg pd.le)
  have hit := cover (mem_ball.mpr (le.trans_lt
    (((le_div_iff₀' pd).mp small).trans_lt (half_lt_self hr))))
  have bound := lip.dist_le_mul _ hit _ (mem_of_mem_nhds near)
  rw [Complex.log_one,dist_zero_right] at bound
  refine ⟨localLog (deriv (product f W)) y x + u,?_,?_⟩
  · rw [Complex.exp_add,localLog_exp nx nr,exp,div_mul_cancel₀ _ nr]
  rw [dist_eq_norm,add_sub_cancel_right,mul_assoc]
  exact bound.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) le dist_nonneg (by positivity))

end CutOverlaps.History.Plane
