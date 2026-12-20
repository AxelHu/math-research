import HolomorphicOverlaps.PlaneSequence

/-!
# From arbitrarily fast distinct pairs to the disk action

In the linearizing coordinate a compact forward-invariant observation
set suffices. Neither a dimension hypothesis on that set nor a bound
on the derivatives of all words in the new coordinate is required.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι κ : Type*} {Ω K D L : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι}
  {μ z : ℂ} {C r : ℝ} {p q : ℕ → List ι} {u : ℕ → ℝ}
  {A : Layout κ} {b : κ → κ}

theorem Chart.anchor (h : Chart Ω φ f μ) (hc : IsCompact K) (hn : K.Nonempty)
    (hs : K ⊆ Ω) (hm : ∀ i, MapsTo (φ i) K K) : Anchor Ω K φ := by
  obtain ⟨x, hx⟩ := hn
  have ht : Tendsto (fun n : ℕ => μ ^ n * x) atTop (𝓝 (0 : ℂ)) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.shrink).mul_const x
  refine ⟨hc, hs, hm, hc.isClosed.mem_of_tendsto ht (Eventually.of_forall ?_)⟩
  intro n
  obtain ⟨w, hw⟩ := h.iterated n
  rw [← hw x (hs hx)]
  exact word_maps hm w hx

def DiskTheorem (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L : Set ℂ)
    (A : Layout κ) (b : κ → κ) (z : ℂ) (r : ℝ) : Prop :=
  ∃ e > 0, A.Room z r e ∧ ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
    ∃ (W : κ → List (Packet ι)) (c : ℝ), Packet.DiskAction Ω φ D L ε m A b e c W ∧
      ∀ s, Guarded L ε m (W s)

variable [Finite ι] [Finite κ]

theorem Chart.fast_disks (h : Chart Ω φ f μ) (hi : ∀ i, InjOn (φ i) Ω)
    (ho : Bornology.IsBounded Ω) (hk : Anchor Ω K φ) (hf : FastOn φ p q K C u)
    (hd : IsOpen D) (hdL : closure D ⊆ interior L) (hc : IsCompact L) (hL : L ⊆ Ω)
    (hm : ∀ i, MapsTo (φ i) D D) (hB : closedBall z r ⊆ D) (ha : A.Room z r 0)
    (hb : Function.Involutive b) (hn : ∀ s, b s ≠ s) : DiskTheorem Ω φ D L A b z r := by
  obtain ⟨M, hM, hΩ⟩ := ho.subset_closedBall_lt 1 (0 : ℂ)
  obtain ⟨v, t, σ, d, hs⟩ := h.selection hk hi
  obtain ⟨g, P, Q, c, δ, hu, hp⟩ := hs.profiles h hk hM.le hΩ hf
    (show 0 < 3 * M by linarith)
  have hl (j : ℕ) : (g j ++ p j).length = (g j ++ q j).length := by
    simp [hf.length j]
  exact h.disk_comparisons hi hu (show 0 < 2 * M by linarith)
    (closedBall_subset_ball (by linarith))
    (hΩ.trans (closedBall_subset_closedBall (by linarith))) hl hp hd hdL hc hL hm hB ha hb hn

theorem Chart.of_failure (h : Chart Ω φ f μ) (hi : ∀ i, InjOn (φ i) Ω)
    (ho : Bornology.IsBounded Ω) (hk : IsCompact K) (hne : K.Nonempty)
    (hK : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K) (hf : ¬ ExponentialLower φ K)
    (hd : IsOpen D) (hdL : closure D ⊆ interior L) (hc : IsCompact L) (hL : L ⊆ Ω)
    (hm : ∀ i, MapsTo (φ i) D D) (hB : closedBall z r ⊆ D) (ha : A.Room z r 0)
    (hb : Function.Involutive b) (hn : ∀ s, b s ≠ s) : DiskTheorem Ω φ D L A b z r := by
  obtain ⟨p, q, hfast⟩ := fast_of_no_lower hk.isBounded hv hf
  exact h.fast_disks hi ho (h.anchor hk hne hK hv) hfast hd hdL hc hL hm hB ha hb hn

theorem Chart.of_gap (h : Chart Ω φ f μ) (hi : ∀ i, InjOn (φ i) Ω)
    (ho : Bornology.IsBounded Ω) (hk : IsCompact K) (hne : K.Nonempty)
    (hK : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K) (heq : ∀ j, (p j).length = (q j).length)
    (hne' : ∀ᶠ j in atTop, ¬ EqOn (word φ (p j)) (word φ (q j)) Ω)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop)
    (hd : IsOpen D) (hdL : closure D ⊆ interior L) (hc : IsCompact L) (hL : L ⊆ Ω)
    (hm : ∀ i, MapsTo (φ i) D D) (hB : closedBall z r ⊆ D) (ha : A.Room z r 0)
    (hb : Function.Involutive b) (hn : ∀ s, b s ≠ s) : DiskTheorem Ω φ D L A b z r := by
  have h₀ := h.anchor hk hne hK hv
  have hdistinct : ∀ᶠ j in atTop, ¬ EqOn (word φ (p j)) (word φ (q j)) K := by
    filter_upwards [hne'] with j hj he
    exact hj (h.patch_unique h₀ one_pos (h.regular _).analytic (h.regular _).analytic
      (he.mono inter_subset_left))
  exact h.fast_disks hi ho h₀ (fast_of_gap hk.isBounded hv heq hdistinct hlog)
    hd hdL hc hL hm hB ha hb hn

end HolomorphicOverlaps
