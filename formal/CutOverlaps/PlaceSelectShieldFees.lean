import CutOverlaps.PlaceSelectShieldContext

/-! Fix transfer, contraction and inverse constants before the target
length is chosen. The small radius also fits inside the comparison
set at the origin. -/
noncomputable section
open Set Metric Filter Topology HolomorphicOverlaps AnalyticOverlaps.Field
open DistinctPressure.PacketGain.Guarding
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets.Shield

variable {A : Type*} [Fintype A] [Nonempty A] {I V U W Ω Δ K : Set ℂ} {φ : A → ℂ → ℂ}
    {o : ℂ} {f : List A}

namespace Context
variable (r : Context φ I)

def Transfer (U V : Set ℂ) (b J C : ℕ) : Prop :=
  ∀ d n : ℕ, 0 < n → ∀ u : ℂ, u ∈ U →
    ∀ F : ℂ → ℂ, Zeros.Bounded V F ((2:ℝ)^b) →
    (∀ t ∈ closedBall u (period (d+J)), ‖F t‖ ≤ period (C*(d+1)*n)) →
    ∀ z ∈ U, ‖F z‖ ≤ period n

theorem Transfer.raise {U V : Set ℂ} {b J c C : ℕ} (h : Transfer U V b 0 c) (le : c ≤ C) :
    Transfer U V b J (C*(J+1)) := by
  intro d n pos u hu F b small
  refine h (d+J) n pos u hu F b ?_
  intro t ht
  rw [Nat.add_zero] at ht
  apply (small t ht).trans
  apply History.Jet.anti
  apply Nat.mul_le_mul_right
  rw [Nat.mul_assoc C]
  exact Nat.mul_le_mul le (by nlinarith)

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
  disk : closedBall (0:ℂ) (period J) ⊆ I
  safe : ∀ z ∈ r.Ω, ∀ w : ℂ, ‖w-z‖ ≤ period J → w ∈ r.Δ
  broad : Transfer r.U r.V b J C
  narrow : Transfer (closure r.Ω) r.Δ 1 J C

omit [Nonempty A] in
theorem fees {δ : ℝ} (pos : 0 < δ) : Nonempty (r.Fees δ) := by
  obtain ⟨b,hb⟩ := Segment.to_dyadic (diam r.V)
  obtain ⟨D,hD⟩ := r.system.extension.room
  obtain ⟨d,hd,sub⟩ := r.domain.compact.exists_cthickening_subset_open r.domain.outer
    r.domain.contains
  obtain ⟨β,hβ,ball⟩ := nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp r.origin)
  obtain ⟨J,pJ,small⟩ := ((eventually_gt_atTop 0).and
    (Ball.periods_zero.eventually (gt_mem_nhds (lt_min hd (lt_min pos hβ))))).exists
  have live : r.Ω.Nonempty := ⟨_,r.eye r.zero⟩
  obtain ⟨c,hc,br⟩ := disk_transfer r.compact r.linked (live.mono (r.domain.sub.trans r.embed))
    r.system.inside b
  obtain ⟨a,_,nr⟩ := disk_transfer r.domain.compact r.conn.closure live.closure
    (r.domain.contains.trans (subset_interior_iff_isOpen.mpr r.domain.outer)) 1
  refine ⟨b,J,max c a*(J+1),D,Nat.mul_pos (hc.trans_le (le_max_left _ _)) (Nat.succ_pos _),pJ,hb,hD,
    small.le.trans ((min_le_right _ _).trans (min_le_left _ _)),
    (closedBall_subset_closedBall (small.le.trans ((min_le_right _ _).trans (min_le_right _ _)))).trans ball,
    ?_,Transfer.raise br (le_max_left _ _),
    Transfer.raise nr (le_max_right _ _)⟩
  intro z hz w le
  apply sub
  exact thickening_subset_cthickening _ _ (mem_thickening_iff.mpr
    ⟨z,subset_closure hz,by rw [dist_eq_norm]; exact le.trans_lt (small.trans_le (min_le_left _ _))⟩)

end Context

end CutOverlaps.History.Sets.Shield
