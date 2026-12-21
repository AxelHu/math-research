import CutOverlaps.ProductTests

/-! Every candidate used by a binary test belongs to the
localization range. This follows from the upper bound on the
normalization and the chosen testing band. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Grid Decision

variable {A X : Type*} [MeasurableSpace A] [MetricSpace X] [CompactSpace X]
    [Fintype A] [Nonempty A] {f : A → Action X}
    {b N a D M h k : ℕ} {t β : ℝ} {Q : Measure (Path A)}
    {P O : Cells (Path A)} {U : Set (Path A)}

theorem ProductTests.bands (s : ProductTests f Q P O U b N a D M β)
    (size : b ≤ N) (w : Window A a N D M h t)
    (start : D*N ≤ k) (stop : k < h) :
    AtBand Q P O U (block 0 b) (coordinates f b s.center s.factor) k β
      (decisionFloor A N / 2) := by
  have pos : (1:ℝ) ≤ N := by exact_mod_cast w.pos
  refine raw_band (τ := width A) (γ := rare A) (L := N) size ?_ ?_ ?_
  · unfold width
    linarith only [pos]
  · unfold rare
    linarith only [pos]
  rintro _ ⟨u,hu,rfl⟩
  have fits := w.endLevel
  obtain ⟨E,mE,read,yes,no⟩ := s.test k start (by omega) u hu
  refine ⟨E,mE,read,yes,?_⟩
  intro v hv low high
  rw [distance] at low high
  refine no v hv ?_ low high
  rcases w.band with exactMode|capBound
  · exact Or.inl exactMode
  right
  exact gap_large s.upper
    ((add_le_add (add_le_add (Nat.cast_le.mpr stop.le) le_rfl) le_rfl).trans capBound) low

end CutOverlaps.Geometric
