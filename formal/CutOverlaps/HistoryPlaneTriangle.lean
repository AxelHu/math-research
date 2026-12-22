import CutOverlaps.HistoryPlaneOrbit
import CutOverlaps.HistoryPlaneTransport
import CutOverlaps.HistoryPlaneArea

/-! The same three anchors work for every pair of prefixes. The
common multiplier in their first-order approximation may rotate
freely, since its determinant is the squared modulus. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open Step

def Stable (μ : ℂ) (ε : ℝ) : Prop :=
  ∀ u v c : ℂ, c ≠ 0 → ‖u-c‖ ≤ ε * ‖c‖ → ‖v-μ*c‖ ≤ ε * ‖c‖ →
    |μ.im| / 2 * ‖c‖ ^ 2 ≤ |detPlane u v|

theorem triangular {ε : ℝ} (pos : 0 < ε) (window : Stable μ ε)
    (dx : 0 < dist x o) (dy : dist y o ≤ dist x o)
    (error : ‖y-o-(x-o)*μ‖ ≤ ε/2 * dist x o)
    {u v c : ℂ} (live : c ≠ 0)
    (first : ‖u-(x-o)*c‖ ≤ ε/2 * dist x o * ‖c‖)
    (second : ‖v-(y-o)*c‖ ≤ ε/2 * dist y o * ‖c‖) :
    |μ.im|/2 * (dist x o * ‖c‖)^2 ≤ |detPlane u v| := by
  rw [dist_eq_norm,← norm_mul]
  have nz := sub_ne_zero.mpr (dist_pos.mp dx)
  apply window _ _ _ (mul_ne_zero nz live)
  · rw [norm_mul,← dist_eq_norm x o]
    rw [mul_assoc (ε/2)] at first
    exact first.trans (mul_le_mul_of_nonneg_right (half_le_self pos.le) (by positivity))
  have bound := second.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left dy (half_pos pos).le) (norm_nonneg _))
  have rest := mul_le_mul_of_nonneg_right error (norm_nonneg c)
  rw [← norm_mul] at rest
  rw [show v-μ*((x-o)*c) = v-(y-o)*c + (y-o-(x-o)*μ)*c by ring,norm_mul (x-o),
    ← dist_eq_norm]
  exact (norm_add_le _ _).trans ((add_le_add bound rest).trans_eq (by ring))

variable [Nonempty A] (d : Distortion.Data f K)

variable {q : Planar f K} {T : Word A k} {a : ℂ} {θ ε : ℝ}

theorem anchors (direction : Direction f K o μ)
    (pos : 0 < ε) (window : Stable μ ε)
    (nn : 0 ≤ θ) (small : θ * d.maximum ≤ ε/4) (na : a ≠ 0) (h : Relative q T a θ) :
    ∃ x ∈ K, ∃ y ∈ K, Address f K x ∧ Address f K y ∧ 0 < dist x o ∧
      ∀ {m n} (W : Word A m) (P : Word A n),
        let value := q.signal W ∘ product f P
        let c := deriv (product f (Fin.append T P)) o * a
        |μ.im|/2 * (dist x o * ‖c‖)^2 ≤
          |detPlane (value x - value o) (value y - value o)| := by
  have hd := d.loss_nn
  have positive : 0 < d.loss + 1 := by positivity
  obtain ⟨x,hx,y,hy,ax,ay,dx,xr,dy,side⟩ :=
    direction.triangle _ (half_pos pos) (ε/4/(d.loss+1)) (by positivity)
  have close : d.loss * dist x o ≤ ε/4 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dx.le).trans
      ((lt_div_iff₀' positive).mp xr).le
  have near := (mul_le_mul_of_nonneg_left dy hd).trans close
  refine ⟨x,hx,y,hy,ax,ay,dx,?_⟩
  intro m n W P
  have live := norm_pos_iff.mp (Curve.positive d (Fin.append T P) direction.center)
  exact triangular pos window dx dy side (mul_ne_zero live na)
    (h.transported d W P hx direction.center nn (by linarith only [small,close]))
    (h.transported d W P hy direction.center nn (by linarith only [small,near]))

end CutOverlaps.History.Plane
