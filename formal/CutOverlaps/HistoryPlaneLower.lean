import CutOverlaps.HistoryPlaneScale
import CutOverlaps.HistoryPlaneTriangle

/-! Quantitative area in the exact scale used by the stopping rule.
All constants are chosen before the prefixes and before the length
of the equally long continuations. -/
noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Plane
open Components TestGeometry

variable {A : Type*} {f : A → ℂ → ℂ} {Δ K : Set ℂ}
    {F G H : ℂ → ℂ} {o z μ x y : ℂ} {m n l k : ℕ}

open Step Continuations

variable [Nonempty A] (d : Distortion.Data f K) {q : Planar f K}
    {T : Word A k} {a : ℂ} {θ ε : ℝ}

def Transverse (q : Planar f K) (x y o : ℂ) (B : ℝ) : Prop :=
  ∀ {m n} (W : Word A m) (P : Word A n),
    let value := q.signal W ∘ product f P
    B * size f K P ^ 2 ≤ |detPlane (value x - value o) (value y - value o)|

theorem area_lower (dir : Direction f K o μ) (pos : 0 < ε) (window : Stable μ ε)
    (nn : 0 ≤ θ) (small : θ * d.maximum ≤ ε/4) (na : a ≠ 0) (h : Relative q T a θ) :
    ∃ x ∈ K, ∃ y ∈ K, Address f K x ∧ Address f K y ∧
      ∃ B : ℝ, 0 < B ∧ Transverse q x y o B := by
  obtain ⟨x,hx,y,hy,ax,ay,dx,bound⟩ := anchors d dir pos window nn small na h
  have pa := norm_pos_iff.mpr na
  have pc := zero_lt_one.trans_le d.big
  have pm := zero_lt_one.trans_le d.large
  have height := half_pos (abs_pos.mpr dir.nonreal)
  let t := dist x o * ((d.C^k)⁻¹ * d.maximum⁻¹) * ‖a‖
  have pt : 0 < t := by unfold t; positivity
  refine ⟨x,hx,y,hy,ax,ay,_,mul_pos height (sq_pos_of_pos pt),?_⟩
  intro m n W P
  have sp : 0 < size f K P := (scale_bounds d ⟨o,dir.center⟩ (extend P) n).1
  apply le_trans _ (bound W P)
  dsimp only
  rw [mul_assoc,← mul_pow,norm_mul]
  apply mul_le_mul_of_nonneg_left _ height.le
  apply pow_le_pow_left₀ (mul_pos pt sp).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tail_scale d T P dir.center) pa.le) dx.le)
  exact le_of_eq (by unfold t; ring)

end CutOverlaps.History.Plane
