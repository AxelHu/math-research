import CutOverlaps.HistoryPlaneChoice

/-! Transport a small triangle through any stopped prefix and the
chosen logarithmic observation. Both errors are relative to the
derivative of the full composition, independent of prefix length. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

variable [Nonempty A] {q : Step.Planar f K} {T : Word A k} {a : ℂ} {θ δ : ℝ}

theorem Relative.upper (h : Relative q T a θ) (W : Word A m) (hx : x ∈ K) (hy : y ∈ K) :
    dist (q.signal W x) (q.signal W y) ≤
      (θ + 1) * ‖a‖ * dist (product f T x) (product f T y) := by
  rw [dist_eq_norm]
  have main := h W x hx y hy
  have triangle := norm_le_norm_sub_add (q.signal W x - q.signal W y)
    ((product f T x - product f T y)*a)
  refine triangle.trans ((add_le_add main le_rfl).trans_eq ?_)
  rw [norm_mul,←dist_eq_norm]
  ring

theorem Relative.lower (h : Relative q T a θ) (W : Word A m) (hx : x ∈ K) (hy : y ∈ K) :
    (1-θ) * ‖a‖ * dist (product f T x) (product f T y) ≤
      dist (q.signal W x) (q.signal W y) := by
  have main := h W x hx y hy
  have triangle := norm_le_norm_sub_add ((product f T x - product f T y)*a)
    (q.signal W x - q.signal W y)
  rw [norm_sub_rev ((product f T x - product f T y)*a),norm_mul,← dist_eq_norm] at triangle
  rw [dist_eq_norm (q.signal W x)]
  linarith only [triangle,main]

variable (d : Distortion.Data f K)

theorem Relative.transported (h : Relative q T a θ) (W : Word A m) (P : Word A n)
    (hx : x ∈ K) (ho : o ∈ K) (nn : 0 ≤ θ)
    (small : θ * d.maximum + d.loss * dist x o ≤ δ) :
    ‖q.signal W (product f P x) - q.signal W (product f P o) -
      (x-o) * (deriv (product f (Fin.append T P)) o * a)‖ ≤
      δ * dist x o * ‖deriv (product f (Fin.append T P)) o * a‖ := by
  let V := Fin.append T P
  let G := product f V
  let u := q.signal W (product f P x) - q.signal W (product f P o)
  have first : ‖u - (G x - G o)*a‖ ≤ θ * ‖a‖ * dist (G x) (G o) := by
    unfold G V
    rw [product_append]
    exact h W _ (Curve.forward d P hx) _ (Curve.forward d P ho)
  have upper : dist (G x) (G o) ≤ d.maximum * ‖deriv G o‖ * dist x o :=
    (d.bilipschitz _ (extend V) ho hx).1
  have second : ‖G x - G o - (x-o)*deriv G o‖ ≤
      d.loss * dist x o ^ 2 * ‖deriv G o‖ := d.quadratic _ (extend V) ho hx
  have e := first.trans (mul_le_mul_of_nonneg_left upper (mul_nonneg nn (norm_nonneg a)))
  have v := mul_le_mul_of_nonneg_right second (norm_nonneg a)
  rw [← norm_mul] at v
  change ‖u - (x-o) * (deriv G o * a)‖ ≤ δ * dist x o * ‖deriv G o * a‖
  rw [show u - (x-o) * (deriv G o * a) = u - (G x-G o)*a +
    (G x-G o - (x-o)*deriv G o)*a by ring]
  refine (norm_add_le _ _).trans ((add_le_add e v).trans ?_)
  rw [norm_mul (deriv G o)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right small dist_nonneg) (by positivity))
  exact le_of_eq (by ring)

end CutOverlaps.History.Plane
