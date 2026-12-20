import HolomorphicOverlaps.PlaneAttenuate

/-!
# Every arrival disk of the induced arena has uniformly small displacement

The constants contain no vertex count, edge count or return length.
-/

noncomputable section
namespace HolomorphicOverlaps
open Metric

def diskConstant (c e r : ℝ) (m : ℕ) :=
  amplitude (sampleGain (2*r) (c^(2*m)*e)) (2*r) e (m+1)

namespace Arena

variable {S I κ : Type*} {b : κ → κ} {F : κ → PartialEquiv I I}
  {A : Layout κ} {p : ℂ} {e η τ c r : ℝ} {n k : ℕ}
  {g : Arena S I κ b F} {G f : S → ℂ → ℂ}

theorem Tracks.uniform (h : g.Tracks A G f e η τ c) (ha : A.Room p r e) (hη : η ≤ 1)
    (hf : ∀ i, Buffered (f i) (A.center (g.label i)) (A.radius (g.label i)) e η)
    (hn : (1/4 : ℝ)^(n+1) ≤ c/2) (ht : τ ≤ cutoff c (n+1) ^ k) :
    ∀ i, ∀ x ∈ g.zone A i, ‖f i x‖ ≤ diskConstant c e r n * (1/2)^k := by
  intro i x hx
  have he := h.radius
  have hc := h.positive
  have hr : 0 < r :=
    dist_nonneg.trans_lt (mem_ball.mp (ha.center_mem he.le (g.label i)))
  obtain ⟨j, y, hy, hz, hb⟩ := h.trail hx (h.cluster ha hx n) k
  unfold diskConstant
  refine (hf j).attenuate (x := y) he (by positivity) (by positivity) h.error.le hη hc
    (by linarith [h.small]) hn ht ?_ ?_ hb
  · simpa only [zone, Layout.disk, add_zero] using hy
  · simpa only [Cluster, Quiet, zone, Layout.disk, add_zero, and_assoc] using hz

end Arena
end HolomorphicOverlaps
