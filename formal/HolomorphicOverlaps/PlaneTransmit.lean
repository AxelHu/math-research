import HolomorphicOverlaps.PlaneBins

/-!
# Backward analytic propagation through an arbitrary word

The loss is exponential in the word length. Each additional letter
multiplies the number of required bits by the same integer N.
No intermediate state is required inside a prescribed block.
-/

noncomputable section
namespace HolomorphicOverlaps.Propagation
open AnalyticOverlaps.Field Set Metric Filter Topology

variable {ι : Type*} {O K : Set ℂ} {φ : ι → ℂ → ℂ} {N : ℕ}

lemma image_interior (h : Regular O (φ i)) (hk : K ⊆ O) (hn : (interior K).Nonempty) :
    (O ∩ interior (φ i '' K)).Nonempty := by
  obtain ⟨x, hx⟩ := hn
  have ho := hk (interior_subset hx)
  refine ⟨φ i x, h.maps ho, mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← (h.analytic x ho).hasStrictDerivAt.map_nhds_eq (h.noncritical _ ho)]
  rw [Filter.mem_map]
  exact mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (subset_preimage_image _ _)

theorem letters [Finite ι] (ho : IsOpen O) (hc : IsPreconnected O)
    (hg : ∀ i, Regular O (φ i)) (hK : IsCompact K) (hk : K ⊆ O)
    (hn : (interior K).Nonempty) :
    ∃ N : ℕ, 0 < N ∧ ∀ i, Reach O (φ i '' K) K N := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ i, Reach O (φ i '' K) K N := by
    apply eventually_all.mpr
    intro i
    obtain ⟨m, _, hm⟩ := compact_reach ho hc (image_interior (hg i) hk hn) hK hk
    filter_upwards [eventually_ge_atTop m] with n hmn
    exact hm.mono hmn
  exact ((eventually_gt_atTop 0).and h).exists

theorem Reach.through_word (hg : ∀ i, Regular O (φ i))
    (hN : ∀ i, Reach O (φ i '' K) K N) (w : List ι) :
    Reach O (word φ w '' K) K (N^w.length) := by
  induction w with
  | nil =>
    intro f _ k ht x hx
    simp only [List.length_nil, pow_zero, one_mul] at ht
    exact ht _ (mem_image_of_mem _ hx)
  | cons i w ih =>
    intro f hf k ht
    apply ih f hf k
    have hr := Regular.words hg w
    have hu : UnitBound O (f ∘ word φ w) :=
      ⟨hf.diff.comp hr.analytic.differentiableOn hr.maps,
        fun z hz => hf.bound _ (hr.maps hz)⟩
    have hv (z : ℂ) (hz : z ∈ φ i '' K) :
        ‖(f ∘ word φ w) z‖ ≤ (1/2 : ℝ)^(N * (N^w.length * k)) := by
      obtain ⟨y, hy, rfl⟩ := hz
      rw [List.length_cons, pow_succ', Nat.mul_assoc] at ht
      exact ht _ (mem_image_of_mem _ hy)
    rintro _ ⟨x, hx, rfl⟩
    exact hN i _ hu _ hv x hx

end HolomorphicOverlaps.Propagation
