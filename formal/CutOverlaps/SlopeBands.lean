import CutOverlaps.SlopeCover
import CutOverlaps.WordDerivative

/-! Uniform entry of all long words into the region with a strictly
contracting slope. Only the original invariant set needs this hypothesis. -/

noncomputable section
open Set Filter Metric Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Components.RegularSystem

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype A] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {I J K : Set 𝕜} (r : RegularSystem g I J)

include r in
theorem outer_bound (live : J.Nonempty) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ a, ∀ z ∈ J, ‖deriv (g a) z‖ ≤ M := by
  have localBound (x : 𝕜) (hx : x ∈ J) (a : A) :
      ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ y in 𝓝 x, ‖deriv (g a) y‖ ≤ M := by
    obtain ⟨d,_,dx⟩ := r.regular a x hx
    exact ⟨‖d‖+1,le_add_of_nonneg_left (norm_nonneg _),
      derivative_near dx (lt_add_one _)⟩
  obtain ⟨M,hM,all⟩ := derivative_cover (fun M => 1 ≤ M) r.compact live localBound
  exact ⟨M,hM,fun a _ hz => interior_subset (all hz) a⟩

include r in
theorem inner_slope (compact : IsCompact K) (live : K.Nonempty) (sub : K ⊆ J)
    (small : ∀ a, ∀ x ∈ K, ‖deriv (g a) x‖ < 1) :
    ∃ ρ : ℝ, (0 < ρ ∧ ρ < 1) ∧ K ⊆ interior {x | ∀ a, ‖deriv (g a) x‖ ≤ ρ} := by
  apply derivative_cover _ compact live
  intro x hx a
  obtain ⟨d,_,dx⟩ := r.regular a x (sub hx)
  have low : ‖d‖ < 1 := by rw [←dx.hasDerivAt.deriv]; exact small _ _ hx
  obtain ⟨ρ,lt,high⟩ := exists_between low
  exact ⟨ρ,⟨(norm_nonneg _).trans_lt lt,high⟩,derivative_near dx lt⟩

include r in
theorem uniform_entry (compact : IsCompact K) (live : K.Nonempty) (sub : K ⊆ J)
    (forward : ∀ a, MapsTo (g a) K K) {U : Set 𝕜} (near : K ⊆ interior U) :
    ∀ᶠ n : ℕ in atTop, ∀ w : Path A, MapsTo (composeMaps g n w) J U := by
  obtain ⟨δ,pos,inside⟩ := compact.exists_cthickening_subset_open isOpen_interior near
  obtain ⟨x,hx⟩ := live
  haveI : CompactSpace J := isCompact_iff_compactSpace.mp r.compact
  filter_upwards [r.outer_shrinks.uniform pos] with n small
  intro w z hz
  have close : dist (composeMaps g n w z) (composeMaps g n w x) ≤ δ := by
    rw [←r.outer_value n w ⟨z,hz⟩,←r.outer_value n w ⟨x,sub hx⟩]
    exact (small w _ _).le
  exact interior_subset (inside (mem_cthickening_of_dist_le _ _ δ K
    (compose_invariant forward n w hx) close))

end CutOverlaps.Components.RegularSystem
