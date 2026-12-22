import CutOverlaps.HistoryPlaneTransport
import CutOverlaps.PairCurveSeparated

/-! Uniform two-sided bounds for the signal in the original metric,
and a lower bound on the scale of the transmitted triangle. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open Step Continuations

variable [Nonempty A] (d : Distortion.Data f K) {q : Planar f K}
    {T : Word A k} {a : ℂ} {θ : ℝ}

theorem tail_scale (T : Word A k) (P : Word A n) (ho : o ∈ K) :
    (d.C^k)⁻¹ * (d.maximum)⁻¹ * size f K P ≤
      ‖deriv (product f (Fin.append T P)) o‖ := by
  have pos := zero_lt_one.trans_le d.big
  have large := zero_lt_one.trans_le d.large
  have hit := Curve.forward d P ho
  have dt : DifferentiableAt ℂ (product f T) (product f P o) := d.derivative _ _ hit
  have dp : DifferentiableAt ℂ (product f P) o := d.derivative _ _ ho
  have low : (d.C^k)⁻¹ ≤ ‖deriv (product f T) (product f P o)‖ :=
    (inv_le_iff_one_le_mul₀ (pow_pos pos _)).mpr
      ((d.derivative_lower k (extend T) hit).trans_eq (mul_comm _ _))
  have smaller : d.maximum⁻¹ * size f K P ≤ ‖deriv (product f P) o‖ :=
    (inv_mul_le_iff₀ large).mpr (Curve.size_bound d P ho)
  rw [product_append,deriv_comp _ dt dp,norm_mul,mul_assoc]
  exact mul_le_mul low smaller (mul_nonneg (inv_pos.mpr large).le
    (scale_bounds d ⟨o,ho⟩ (extend P) n).1.le) (norm_nonneg _)

include d in
theorem Relative.metric (h : Relative q T a θ) (pos : 0 < θ) (small : θ < 1)
    (nz : a ≠ 0) (live : K.Nonempty) :
    ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ {m} (W : Word A m), ∀ x ∈ K, ∀ y ∈ K,
      lo * dist x y ≤ dist (q.signal W x) (q.signal W y) ∧
      dist (q.signal W x) (q.signal W y) ≤ hi * dist x y := by
  have pa := norm_pos_iff.mpr nz
  have large := zero_lt_one.trans_le d.large
  have pl : 0 < size f K T := (scale_bounds d live (extend T) k).1
  have pt := sub_pos.mpr small
  refine ⟨(1-θ)*‖a‖*(size f K T/(d.maximum*d.maximum)),(θ+1)*‖a‖,
    by positivity,by positivity,?_⟩
  intro m W x hx y hy
  have le := (Curve.contracts d T hx hy).trans (mul_le_of_le_one_left dist_nonneg
    (pow_le_one₀ d.small.1.le d.small.2.le))
  rw [mul_assoc ((1-θ)*‖a‖)]
  exact ⟨(mul_le_mul_of_nonneg_left (Curve.secants d T hx hy).1 (by positivity)).trans
    (h.lower W hx hy),(h.upper W hx hy).trans (mul_le_mul_of_nonneg_left le (by positivity))⟩

theorem prefix_lipschitz {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ {m} (W : Word A m), ∀ x ∈ K, ∀ y ∈ K,
      dist (q.signal W x) (q.signal W y) ≤ B * dist x y)
    (W : Word A m) (P : Word A n) (hx : x ∈ K) (hy : y ∈ K) :
    dist (q.signal W (product f P x)) (q.signal W (product f P y)) ≤
      B * d.maximum * dist x y * size f K P := by
  apply (bound W _ (Curve.forward d P hx) _ (Curve.forward d P hy)).trans
  exact (mul_le_mul_of_nonneg_left (Curve.secants d P hx hy).2 pos).trans_eq (by ring)

end CutOverlaps.History.Plane
