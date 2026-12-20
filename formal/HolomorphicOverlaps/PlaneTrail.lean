import HolomorphicOverlaps.PlaneInterpolate

/-!
# A common forward continuation of the test point and its entire cloud
-/

noncomputable section
namespace HolomorphicOverlaps.Arena
open Metric

variable {S I κ : Type*} {b : κ → κ} {F : κ → PartialEquiv I I}
  {A : Layout κ} {p : ℂ} {e η τ c r s d : ℝ} {n : ℕ}
  {g : Arena S I κ b F} {G f : S → ℂ → ℂ} {i j : S} {x : ℂ}

def Cluster (g : Arena S I κ b F) (A : Layout κ) (f : S → ℂ → ℂ) (τ : ℝ)
    (i : S) (x : ℂ) (n : ℕ) (s d : ℝ) :=
  Cloud (fun z => g.Quiet A f τ i z ∧ ‖z - x‖ ≤ d) n s

namespace Tracks

lemma cluster (h : g.Tracks A G f e η τ c) (ha : A.Room p r e) (hx : x ∈ g.zone A i)
    (n : ℕ) : g.Cluster A f τ i x (n+1) (c^(2*n)*e) (2*r) := by
  obtain ⟨Z, hc, hm, hl⟩ := h.spread ha n i
  refine ⟨Z, hc, ?_, hl⟩
  intro z hz
  have h₁ := mem_ball.mp (ha.inside _ (A.disk_mono _ h.radius.le (hm z hz).1))
  have h₂ := mem_ball.mp (ha.inside _ (A.disk_mono _ h.radius.le hx))
  refine ⟨hm z hz, ?_⟩
  rw [← dist_eq_norm]
  linarith [dist_triangle z p x, dist_comm p x]

lemma advance (h : g.Tracks A G f e η τ c) (hij : g.join i j)
    (hx : x ∈ g.zone A i) (hz : g.Cluster A f τ i x n s d) :
    g.Cluster A f τ j (G j x) n (c*s) ((1/4)*d) := by
  refine Cloud.map hz (G j) h.positive ?_ ?_
  · intro z hu
    exact ⟨h.keep hij z hu.1, (h.upper hij z hu.1.1 x hx).trans
      (mul_le_mul_of_nonneg_left hu.2 (by norm_num))⟩
  · exact fun z hz w hw => h.lower hij hij z hz.1.1 w hw.1.1

theorem trail (h : g.Tracks A G f e η τ c) (hx : x ∈ g.zone A i)
    (hz : g.Cluster A f τ i x n s d) (k : ℕ) :
    ∃ j y, y ∈ g.zone A j ∧ g.Cluster A f τ j y n (c^k*s) ((1/4)^k*d) ∧
      c^k * ‖f i x‖ ≤ 2*τ + ‖f j y‖ := by
  induction k with
  | zero =>
    refine ⟨i, x, hx, by simpa using hz, ?_⟩
    rw [pow_zero, one_mul]
    exact le_add_of_nonneg_left (by linarith [h.error])
  | succ k ih =>
    obtain ⟨j, y, hy, hu, hb⟩ := ih
    obtain ⟨l, hl⟩ := g.forward j
    refine ⟨l, G l y, h.image hl hy, ?_, ?_⟩
    · rw [pow_succ' c, pow_succ' (1/4 : ℝ), mul_assoc c, mul_assoc (1/4 : ℝ)]
      exact h.advance hl hy hu
    · rw [pow_succ' c, mul_assoc]
      have hh := mul_le_mul_of_nonneg_left hb h.positive.le
      have hc := mul_le_mul_of_nonneg_right h.small.le h.error.le
      linarith [h.pull hl y hy, h.error]

end Tracks
end HolomorphicOverlaps.Arena
