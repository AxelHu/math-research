import CutOverlaps.PacketGainTraceRead

/-! Fix all inverse and continuation constants before the
targets, including the length and positions of the guards. -/

noncomputable section
open Set Metric Filter Topology CutOverlaps MobiusOverlaps.Cuts
open CutOverlaps.Components CutOverlaps.Phase
open HolomorphicOverlaps AnalyticOverlaps.Field
open scoped Classical Pointwise
namespace DistinctPressure.PacketGain.Guarding
open Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {φ : σ → ℂ → ℂ} {n : ℕ}

namespace Atlas
variable (r : Atlas G)

def Transfer (U V : Set ℂ) (b C : ℕ) : Prop :=
  ∀ d n : ℕ, 0 < n → ∀ u : ℝ, (u:ℂ) ∈ U →
    ∀ F : ℂ → ℂ, Zeros.Bounded V F ((2:ℝ)^b) →
    (∀ t ∈ Icc u (u+period d), ‖F t‖ ≤ period (C*(d+1)*n)) →
    ∀ z ∈ U, ‖F z‖ ≤ period n

theorem Transfer.raise {U V : Set ℂ} {b c C : ℕ} (h : Transfer U V b c) (le : c ≤ C) :
    Transfer U V b C := by
  intro d n pos u hu F b small
  exact h d n pos u hu F b fun t ht =>
    (small t ht).trans (History.Jet.anti (Nat.mul_le_mul_right n (Nat.mul_le_mul_right _ le)))

structure Fees (δ : ℝ) where
  b : ℕ
  J : ℕ
  C : ℕ
  D : ℕ
  charge : 0 < C
  fine : 0 < J
  diameter : diam r.V ≤ (2:ℝ)^b
  inverse : Room r.system.extension D
  small : period J ≤ δ
  safe : ∀ z ∈ r.Ω, ∀ w : ℂ, ‖w-z‖ ≤ period J → w ∈ r.Δ
  broad : Transfer r.U r.V b C
  narrow : Transfer (closure r.Ω) r.Δ 1 C

omit [Nonempty σ] in
theorem fees {δ : ℝ} (pos : 0 < δ) : Nonempty (r.Fees δ) := by
  obtain ⟨b,hb⟩ := Segment.to_dyadic (diam r.V)
  obtain ⟨D,hD⟩ := r.system.extension.room
  obtain ⟨d,hd,sub⟩ := r.domain.compact.exists_cthickening_subset_open r.domain.outer
    r.domain.contains
  obtain ⟨J,pJ,small⟩ := ((eventually_gt_atTop 0).and
    (Ball.periods_zero.eventually (gt_mem_nhds (lt_min hd pos)))).exists
  have live : r.Ω.Nonempty := ⟨_,r.line 0⟩
  obtain ⟨c,hc,br⟩ := varying r.compact r.linked (live.mono (r.domain.sub.trans r.embed))
    r.system.inside b
  obtain ⟨a,_,nr⟩ := varying r.domain.compact r.conn.closure live.closure
    (r.domain.contains.trans (subset_interior_iff_isOpen.mpr r.domain.outer)) 1
  refine ⟨b,J,max c a,D,hc.trans_le (le_max_left _ _),pJ,hb,hD,
    small.le.trans (min_le_right _ _),?_,Transfer.raise br (le_max_left _ _),
    Transfer.raise nr (le_max_right _ _)⟩
  intro z hz w le
  apply sub
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨z,subset_closure hz,by rw [dist_eq_norm]; exact le.trans_lt (small.trans_le (min_le_left _ _))⟩)

end Atlas
end DistinctPressure.PacketGain.Guarding
