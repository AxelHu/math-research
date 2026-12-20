import AnalyticOverlaps.FieldAmbient
import AnalyticOverlaps.FieldPacking
import AnalyticOverlaps.FieldZoom

/-!
# Distortion bounds for a binary family of actual holomorphic words

The two blocks can be taken to be fixed large positive powers in a
linearizing coordinate. The estimates below are proved by induction
from derivative bounds on the individual blocks.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

structure Blocks (B : Bool → ℂ → ℂ) (Ω : Set ℂ) (σ ρ D : ℝ) : Prop where
  open_domain : IsOpen Ω
  analytic : ∀ i, Branch Ω (B i)
  positive : 0 < σ
  ordered : σ ≤ ρ
  upper : ρ < 1
  distortion : 0 ≤ D
  slope : ∀ i, ∀ z ∈ Ω, σ ≤ ‖deriv (B i) z‖ ∧ ‖deriv (B i) z‖ ≤ ρ
  second : ∀ i, ∀ z ∈ Ω,
    ‖deriv (deriv (B i)) z‖ ≤ D * (1 - ρ) * ‖deriv (B i) z‖

variable {Ω : Set ℂ} {B : Bool → ℂ → ℂ} {σ ρ D : ℝ} {m : ℕ}

lemma Branch.second_comp {F H : ℂ → ℂ} (hF : Branch Ω F) (hH : Branch Ω H)
    (ho : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω) :
    deriv (deriv (F ∘ H)) z =
      deriv (deriv F) (H z) * deriv H z * deriv H z +
        deriv F (H z) * deriv (deriv H) z := by
  have he : deriv (F ∘ H) =ᶠ[𝓝 z] fun x => deriv F (H x) * deriv H x := by
    filter_upwards [ho.mem_nhds hz] with x hx
    exact ((hF.analytic _ (hH.maps hx)).differentiableAt.hasDerivAt.comp x
      (hH.analytic x hx).differentiableAt.hasDerivAt).deriv
  have hd := (hF.analytic.deriv _ (hH.maps hz)).differentiableAt.hasDerivAt.comp z
    (hH.analytic z hz).differentiableAt.hasDerivAt
  exact ((hd.mul (hH.analytic.deriv z hz).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    he).deriv

namespace Blocks

lemma branch (h : Blocks B Ω σ ρ D) (w : Fin m → Bool) : Branch Ω (binary B m w) := by
  induction m with
  | zero =>
    exact ⟨analyticOnNhd_id, mapsTo_id _, fun z _ => by simp [binary],
      fun x _ => Complex.ofReal_im x⟩
  | succ m ih => exact (h.analytic _).comp (ih _)

theorem bounds (h : Blocks B Ω σ ρ D) (w : Fin m → Bool) {z : ℂ} (hz : z ∈ Ω) :
    σ ^ m ≤ ‖deriv (binary B m w) z‖ ∧ ‖deriv (binary B m w) z‖ ≤ ρ ^ m ∧
      ‖deriv (deriv (binary B m w)) z‖ ≤
        D * (1 - ρ ^ m) * ‖deriv (binary B m w) z‖ := by
  induction m with
  | zero =>
    have hd : deriv (id : ℂ → ℂ) = (fun _ => 1) := by
      funext x
      exact (hasDerivAt_id x).deriv
    simp [binary, hd]
  | succ m ih =>
    let F := B (w 0)
    let A := binary B m (fun i => w i.succ)
    have hF : Branch Ω F := h.analytic _
    have hA : Branch Ω A := h.branch _
    have hm := hA.maps hz
    have hi := ih (fun i => w i.succ)
    have hx : σ ≤ ‖deriv F (A z)‖ ∧ ‖deriv F (A z)‖ ≤ ρ := h.slope _ _ hm
    have hd : deriv (F ∘ A) z = deriv F (A z) * deriv A z :=
      ((hF.analytic _ hm).differentiableAt.hasDerivAt.comp z
        (hA.analytic z hz).differentiableAt.hasDerivAt).deriv
    have hr : 0 ≤ ρ := le_trans h.positive.le h.ordered
    change σ ^ (m + 1) ≤ ‖deriv (F ∘ A) z‖ ∧ ‖deriv (F ∘ A) z‖ ≤ ρ ^ (m + 1) ∧
      ‖deriv (deriv (F ∘ A)) z‖ ≤ D * (1 - ρ ^ (m + 1)) * ‖deriv (F ∘ A) z‖
    rw [hd, norm_mul, pow_succ', pow_succ']
    refine ⟨mul_le_mul hx.1 hi.1 (pow_nonneg h.positive.le _) (norm_nonneg _),
      mul_le_mul hx.2 hi.2.1 (norm_nonneg _) hr, ?_⟩
    rw [hF.second_comp hA h.open_domain hz]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul, norm_mul]
    let X := ‖deriv F (A z)‖
    let Y := ‖deriv A z‖
    have hX : 0 ≤ X := norm_nonneg _
    have hY : 0 ≤ Y := norm_nonneg _
    have hP : 0 ≤ D * (1 - ρ) * X * Y :=
      mul_nonneg (mul_nonneg (mul_nonneg h.distortion (sub_nonneg.mpr h.upper.le)) hX) hY
    have hf₂ : ‖deriv (deriv F) (A z)‖ ≤ D * (1 - ρ) * X := h.second _ _ hm
    have hleft : ‖deriv (deriv F) (A z)‖ * Y * Y ≤ D * (1 - ρ) * X * Y * ρ ^ m :=
      mul_le_mul (mul_le_mul_of_nonneg_right hf₂ hY) hi.2.1 hY hP
    apply (add_le_add hleft (mul_le_mul_of_nonneg_left hi.2.2 hX)).trans
    change D * (1 - ρ) * X * Y * ρ ^ m + X * (D * (1 - ρ ^ m) * Y) ≤
      D * (1 - ρ * ρ ^ m) * (X * Y)
    exact le_of_eq (by ring)

lemma logControl (h : Blocks B Ω σ ρ D) (w : Fin m → Bool) {r : ℝ} (hr : 0 ≤ r)
    (hsub : closedBall (0 : ℂ) r ⊆ Ω) :
    LogControl (deriv (binary B m w)) 0 r D := by
  refine ⟨hr, h.distortion, (h.branch w).analytic.deriv.mono hsub, ?_⟩
  intro z hz
  apply (h.bounds w (hsub hz)).2.2.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact mul_le_of_le_one_right h.distortion
    (sub_le_self _ (pow_nonneg (h.positive.le.trans h.ordered) _))

end Blocks
end AnalyticOverlaps.Field
