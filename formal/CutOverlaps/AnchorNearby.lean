import CutOverlaps.AnchorTypical

/-! An image of a fixed anchor differs from the actual starting
point by at most a constant times the derivative. Given the
starting grid, count only these nearby grid values. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

def width := d.maximum^2 * Metric.diam I

omit [MeasurableSingletonClass A] [Fintype A] [Fintype K] [CompactSpace I] in
theorem near (u : Path A) (z : I) {n : ℕ} {a : ℝ} {y : Path A} (good : y ∈ tame g z a n) :
    dist (s.point (sample n u y)) (s.point y) ≤ width d*tolerance (a*n) := by
  rw [Subtype.dist_eq,sample_value,←s.image_exact n y]
  let z₀ := s.point (shift n y)
  have dd := (d.derivatives n y z.property z₀.property).upper.trans
    (mul_le_mul_of_nonneg_left good (zero_le_one.trans d.large))
  have span := Metric.dist_le_diam_of_mem d.compact.isBounded (s.point u).property z₀.property
  refine (d.bilipschitz n y z₀.property (s.point u).property).1.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left dd (zero_le_one.trans d.large))
    span dist_nonneg (mul_nonneg (zero_le_one.trans d.large)
      (mul_nonneg (zero_le_one.trans d.large) (tolerance_pos _).le))).trans_eq ?_
  unfold width
  ring

open scoped Classical

omit [CompactSpace I] in
theorem nearby (u : Path A) (z : I) {n L W : ℕ} {a : ℝ}
    (bound : 2*period L+width d*tolerance (a*n) ≤ (2:ℝ)*2^W*period L) :
    Lists (reading s.coding n L u)
      ((s.coding.cell 0 L).pair (emergency (tame_stable g z a n))) (boxes K (2*2^W)) := by
  intro x
  by_cases hx : x ∈ tame g z a n
  · obtain ⟨U,card,_,all⟩ := spatial_cells s.coding L (2*2^W) x
    refine ⟨U.image (fun E => sample n u ⁻¹' E),Finset.card_image_le.trans card,?_⟩
    intro y hit
    rw [at_reading]
    refine Finset.mem_image.mpr ⟨_,all (sample n u y) ?_,rfl⟩
    intro i
    push_cast
    have good := (emergency_good _ hx).mp hit.2
    have output := s.lower _ _ _ (period_pos _).le (Coding.within_of_cell hit.1)
    have adj := near s d u z good
    rw [dist_comm] at adj
    exact (s.upper _ _ i).trans ((dist_triangle _ _ _).trans
      ((add_le_add output adj).trans bound))
  refine ⟨{(reading s.coding n L u).atPoint x},?_,?_⟩
  · rw [Finset.card_singleton]
    exact Nat.succ_le_of_lt (by unfold boxes; positivity)
  intro y hit
  have eq := emergency_bad _ hx hit.2
  exact Finset.mem_singleton.mpr
    ((reading s.coding n L u).stable (Signal.records (sample_index _ _ _ _) x eq))

omit [CompactSpace I] in
theorem location_price (u : Path A) (z : I) {n L W : ℕ} {a : ℝ}
    (bound : 2*period L+width d*tolerance (a*n) ≤ (2:ℝ)*2^W*period L) :
    entropy p.law univ (reading s.coding n L u)
      ((s.coding.cell 0 L).pair (emergency (tame_stable g z a n))) ≤
        Fintype.card K*((W:ℝ)+3) := by
  have price := (nearby s d u z bound).price p.law (by unfold boxes; positivity)
    MeasurableSet.univ
  rw [probReal_univ,one_mul] at price
  exact price.trans (Presentation.full_price K W)

end CutOverlaps.Anchor
