import HolomorphicOverlaps.PlaneWitness

/-!
# One comparison, at two possibly different input points
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {U X Y : Type*} {D L : Set ℂ} {A : U → ℂ → ℂ} {S : X → ℂ → ℂ}
  {R : Y → ℂ → ℂ} {f : U → PartialEquiv Y X} {ε B : ℝ}

def cost (B : ℝ) := 1 + B * (2 + B)

theorem Witness.compare (h : Witness D L A f S R ε) (hs : Secants L A B)
    (hd : D ⊆ L) {p : U × U} {y : Y} (hy : y ∈ (compareMap f p).source)
    {x x' z z' : ℂ} (hx : x ∈ D) (hx' : x' ∈ D) (hz : z ∈ D) (hz' : z' ∈ D)
    (he : A p.1 x' = A p.2 x) (he' : A p.1 z' = A p.2 z) :
    ε + ‖R (compareMap f p y) x' - z'‖ ≤ cost B * (ε + ‖R y x - z‖) := by
  have hv : y ∈ (f p.2).source := hy.1
  have hu : f p.2 y ∈ (f p.1).target := hy.2
  have hu' : compareMap f p y ∈ (f p.1).source := (f p.1).map_target hu
  have hp : f p.1 (compareMap f p y) = f p.2 y := (f p.1).right_inv hu
  have h₁ := h.edge p.2 y hv x hx
  have h₂ := h.edge p.1 _ hu' x' hx'
  rw [hp, he, norm_sub_rev] at h₂
  have h₃ := hs.upper p.2 _ (h.guarded y hx) z (hd hz)
  have h₄ := hs.reverse p.1 _ (h.guarded (compareMap f p y) hx') z' (hd hz')
  rw [he'] at h₄
  have hu₁ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₂ h₁)
  have hu₂ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu₁ h₃)
  have he₀ := h.nonneg
  have hp' := hs.positive
  refine (add_le_add le_rfl
    (h₄.trans (mul_le_mul_of_nonneg_left hu₂ hp'.le))).trans ?_
  have hle : ε + ε + B * ‖R y x - z‖ ≤ (2 + B) * (ε + ‖R y x - z‖) := by
    nlinarith [norm_nonneg (R y x - z)]
  unfold cost
  linarith [mul_le_mul_of_nonneg_left hle hp'.le, norm_nonneg (R y x - z)]

end HolomorphicOverlaps
