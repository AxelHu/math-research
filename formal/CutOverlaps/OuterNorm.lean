import CutOverlaps.HeightTests

/-! The two norms in the logarithmic ratio can be taken
directly on the domains of a compact enlargement. The upper
bound on the outer norm is independent of word length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] {f : A → Action X}

theorem inner_le_outer (g : Extension f Y) (b : ℕ) (u v : Path A) :
    difference f b u v ≤ difference g.outer b u v := by
  apply (Action.sup_le dist_nonneg).mpr
  intro x
  have point := Action.at_le (multiply g.outer b u) (multiply g.outer b v) (g.incl x)
  rwa [g.word,g.word,g.isometry.dist_eq] at point

theorem outer_bound (g : Extension f Y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ b : ℕ, ∀ u v : Path A, 0 < difference f b u v →
      0 < difference g.outer b u v ∧ difference g.outer b u v ≤ (2:ℝ)^B := by
  obtain ⟨B,high⟩ := exists_nat_gt (Metric.diam (univ : Set Y))
  refine ⟨B,Nat.cast_nonneg _,?_⟩
  intro b u v pos
  refine ⟨pos.trans_le (inner_le_outer g b u v),?_⟩
  rw [Real.rpow_natCast]
  apply (Action.sup_le (by positivity)).mpr
  intro y
  exact (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)).trans
    (high.le.trans (by exact_mod_cast B.lt_two_pow_self.le))

end CutOverlaps.Geometric
