import HolomorphicOverlaps.PlaneArrows

/-!
# Uniform constants chosen before the finite state space and transition
-/

noncomputable section
namespace HolomorphicOverlaps.Packet
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {ι κ U I : Type*} {Ω D L : Set ℂ} {φ : ι → ℂ → ℂ}
  {δ η e a B M : ℝ} {m : ℕ} {c : Coding ι U m}
  {A : Layout κ} {b : κ → κ} {W : κ → List (Packet ι)}

structure Control (D L : Set ℂ) (φ : ι → ℂ → ℂ) (c : Coding ι U m)
    (W : κ → List (Packet ι)) (e η B M : ℝ) : Prop where
  positive : 0 < η
  half : η ≤ e / 2
  guard : ∀ y ∈ D, closedBall y η ⊆ L
  secants : Secants L (c.map φ) B
  constant : 0 < M
  bound : ∀ s, cost B ^ (W s).length * (1 + B) ≤ M

theorem control [Finite κ] [Finite U] (h : GuardDomain Ω D L φ) (c : Coding ι U m)
    (W : κ → List (Packet ι)) (he : 0 < e) :
    ∃ η B M, Control D L φ c W e η B M := by
  obtain ⟨η, hη, hh, hg⟩ := h.radius he
  obtain ⟨B, hs⟩ := h.secants c
  have hu : ∀ᶠ M : ℝ in atTop, ∀ s, cost B ^ (W s).length * (1 + B) ≤ M :=
    eventually_all.mpr (fun _ => eventually_ge_atTop _)
  obtain ⟨M, hM, hm⟩ := ((eventually_gt_atTop 0).and hu).exists
  exact ⟨η, B, M, hη, hh, hg, hs, hM, hm⟩

structure Intertwines (A : Layout κ) (b : κ → κ) (W : κ → List (Packet ι))
    (F : κ → PartialEquiv I I) (R : I → ℂ → ℂ) (e ε : ℝ) : Prop where
  inverse : ∀ s, F (b s) = (F s).symm
  edge : ∀ s y, y ∈ (F s).source → ∀ x ∈ A.allowed (b s) (e / 2),
    ‖R (F s y) (eval (W s) x) - eval (W s) (R y x)‖ ≤ ε

variable [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ}
  {E : I → Prop} {C N : Cut I} {T : Transition w₀ E C N U}
  {S R P Q : I → ℂ → ℂ} {ε : ℝ}

theorem Control.intertwines (g : Control D L φ c W e η B M)
    (h : GuardDomain Ω D L φ) (hw : DiskAction Ω φ D L δ m A b e a W)
    (hr : CloseOn D R η) (hs : Representatives T D L (c.map φ) S R P Q ε)
    (f : U → PartialEquiv I I) (hf : T.Supported f) :
    Intertwines A b W (graph W c f) R e (M * ε) := by
  have hg (y : I) : MapsTo (R y) D L := by
    intro x hx
    apply g.guard x hx
    rw [mem_closedBall, dist_eq_norm]
    exact hr y x hx
  have hwit := hs.witness g.secants (fun u => word_maps h.returns (c.decode u)) hg f hf
  refine ⟨hw.symmetry c f, ?_⟩
  intro s y hy x hx
  have he := hw.transport h.inner g.secants hwit hr g.positive.le g.half s hy hx
  rw [← mul_assoc] at he
  exact he.trans (mul_le_mul_of_nonneg_right (g.bound s) hs.nonneg)

end HolomorphicOverlaps.Packet
