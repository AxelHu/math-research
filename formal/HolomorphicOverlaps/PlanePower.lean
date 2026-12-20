import HolomorphicOverlaps.PlaneDyadic

/-!
# Common powers for all possible arrival labels

The loss is selected before choosing the graph or the analytic states.
-/

noncomputable section
namespace HolomorphicOverlaps
open Set Metric Filter Topology

structure Power {κ : Type*} (A : Layout κ) (D K : Set ℂ) (e r c : ℝ) where
  order : ℕ
  steps : ℕ
  loss : ℕ
  positive : 0 < loss
  scale : (1/4 : ℝ)^(order+1) ≤ c/2
  reach : ∀ i, Propagation.Reach D (A.disk i 0) K steps
  inside : ∀ i, A.disk i e ⊆ D
  consume : ∀ k : ℕ, 0 < k → ∃ j : ℕ,
    (1/2 : ℝ)^(loss*k) ≤ cutoff c (order+1) ^ j ∧
    diskConstant c e r order * (1/2)^j ≤ (1/2 : ℝ)^(steps*k)

variable {κ : Type*} {A : Layout κ} {p : ℂ} {D K : Set ℂ} {e r c : ℝ}

theorem Layout.Room.power [Finite κ] (ha : A.Room p r e) (he : 0 < e)
    (hc : 0 < c) (hp : closedBall p r ⊆ D) (ho : IsOpen D) (hd : IsPreconnected D)
    (hk : IsCompact K) (hs : K ⊆ D) : Nonempty (Power A D K e r c) := by
  have hi (i : κ) : A.disk i e ⊆ D := (ha.inside i).trans (ball_subset_closedBall.trans hp)
  have hr : ∀ᶠ N : ℕ in atTop, ∀ i, Propagation.Reach D (A.disk i 0) K N := by
    apply eventually_all.mpr
    intro i
    have hn : (D ∩ interior (A.disk i 0)).Nonempty := by
      refine ⟨A.center i, hi i (ha.center he.le i), ?_⟩
      exact interior_maximal ball_subset_closedBall isOpen_ball
        (mem_ball_self (by simpa using ha.pos i : 0 < A.radius i + 0))
    obtain ⟨N, _, hu⟩ := Propagation.compact_reach ho hd hn hk hs
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hu.mono hM
  obtain ⟨N, hN⟩ := hr.exists
  obtain ⟨n, hn⟩ := choose_order hc
  have ht : 0 < cutoff c (n+1) := by unfold cutoff; positivity
  obtain ⟨M, hm, hv⟩ := absorb_power (diskConstant c e r n) ht N
  exact ⟨⟨n, N, M, hm, hn, hN, hi, hv⟩⟩

end HolomorphicOverlaps
