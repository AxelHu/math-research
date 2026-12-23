import CutOverlaps.HistoryScanNoise

/-! The short-step hypothesis and the nonzero marked
displacement force the required lower Lipschitz bound. This
saves a separate comparison for the second clock derivative. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

namespace Frame
open Disks
local notation "W" => RealMultipliers.word φ
variable {z x y d a τ : ℂ} {E α B t ε δ R S e : ℝ} {M : ℕ}

variable [Fintype A] (g : Ground F K D I V i r)
    {P Q B₀ O U V₀ : List A} {p : ℕ}

variable (gap : Gap φ I O Q α B E)
include g gap

theorem Gap.inverse (p : ℕ) (B₀ : List A) (pt : 0 < t)
    (hx : x ∈ I) (hy : y ∈ I)
    (short : ‖step φ O B₀ r p (difference φ O Q 0) x‖ ≤ t) :
    α*E / (g.data.maximum^2*t) * dist y x ≤
      dist (W (clock O i p B₀) y) (W (clock O i p B₀) x) := by
  have big := zero_lt_one.trans_le g.data.large
  have cap := gap.low.trans ((effect_norm g O B₀ p (difference φ O Q 0) hx).1.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left short (norm_nonneg _)) big.le))
  have h := (g.lipschitz (clock O i p B₀) (g.base.sys.sub hx) (g.base.sys.sub hy)).2
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right cap (dist_nonneg (x:=y) (y:=x)),
    mul_le_mul_of_nonneg_left h (mul_pos big pt).le]

theorem Gap.fits (p : ℕ) (B₀ : List A) (pt : 0 < t) (pos : 0 < E) (live : 0 < α)
    (margin : ∀ x ∈ K, closedBall x t ⊆ I)
    (short : ∀ x ∈ I, ‖step φ O B₀ r p (difference φ O Q 0) x‖ ≤ t)
    (fine : noise g B (‖r‖^p) t ≤ e)
    (price : Walk.expense M * (8*e) * g.data.maximum^2 ≤ δ*α) :
    Walk.Fits I K M t (e*E) δ (W (clock O i p B₀)) (W (clock Q i p B₀))
      (step φ O B₀ r p (difference φ O Q 0)) := by
  have sub := g.base.sub.trans interior_subset
  have inner (x) (hx : x ∈ K) : x+step φ O B₀ r p (difference φ O Q 0) x ∈ I := by
    apply margin x hx
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    exact short _ (sub hx)
  have big := zero_lt_one.trans_le g.data.large
  refine ⟨fun x hx => (gap.displacement g p B₀ (sub hx) (inner x hx) (short _ (sub hx))).trans
    (mul_le_mul_of_nonneg_right fine pos.le),inner,α*E / (g.data.maximum^2*t),by positivity,?_,
      fun x hx y hy => gap.inverse g p B₀ pt hx hy (short x hx)⟩
  rw [←mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right price (mul_pos pos pt).le]

end Frame

end CutOverlaps.History.Sets.Scan
