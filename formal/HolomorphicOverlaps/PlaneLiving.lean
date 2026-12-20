import HolomorphicOverlaps.PlaneControl
import AnalyticOverlaps.GuardChain

/-!
# Every graph vertex incident with an arrow has a witness

The empty comparison list is excluded by the contraction on its own
label disk. This avoids requiring any displacement condition on dummy
representatives attached to labels not used by the conditioned event.
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι κ I U : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}
  {p : ℂ} {δ e a r : ℝ} {m : ℕ}

lemma DiskAction.nonempty (h : DiskAction Ω φ D L δ m A b e a W)
    (he : 0 ≤ e) (ha : A.Room p r e) (hn : ∀ s, b s ≠ s) (s : κ) :
    W s ≠ [] := by
  intro hempty
  have hu := (h.disks s).upper _ (A.into_allowed (hn s).symm e (ha.center he s))
  rw [hempty] at hu
  change ‖deriv (id : ℂ → ℂ) (A.center s)‖ ≤ (1 : ℝ) / 4 at hu
  norm_num at hu

variable [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ}
  {E : I → Prop} {C N : Cut I} {T : Transition w₀ E C N U}

def Living (E : I → Prop) (N : Cut I) (F : κ → PartialEquiv I I) : Prop :=
  ∀ s y, y ∈ (F s).source → ∃ i, E i ∧ N.label i = y

theorem living (c : Coding ι U m) (f : U → PartialEquiv I I)
    (hf : T.Supported f) (hn : ∀ s, W s ≠ []) : Living E N (graph W c f) := by
  intro s y hy
  rw [graph] at hy
  cases he : W s with
  | nil => exact (hn s he).elim
  | cons a w =>
    rw [he] at hy
    have hy' : y ∈ (f (c.encode a.num)).source := hy.1.1
    obtain ⟨i, hi, _, hv, _⟩ := hf _ y hy'
    exact ⟨i, hi, hv⟩

omit [Fintype I] [DecidableEq I] in
theorem Intertwines.target {F : κ → PartialEquiv I I} {R : I → ℂ → ℂ}
    (h : Intertwines A b W F R e δ) (hl : Living E N F) (s : κ) (y : I)
    (hy : y ∈ (F s).target) : ∃ i, E i ∧ N.label i = y :=
  hl (b s) y (by rw [h.inverse]; exact hy)

end HolomorphicOverlaps.Packet
