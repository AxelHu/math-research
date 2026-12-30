module
public import CommutingLifts.MatroidTestsLiftRank
public import CommutingLifts.MatroidTestsMatroid

/-!
# Quotients of the complete graphic matroid are closed under Higgs lifts
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions HRank
open scoped ENat

namespace Graphic

variable {s d e k : ℕ} (B : Graphic s d) (Q : Graphic s e)
    (h : Below B.M Q.M) (hk : d + k ≤ e)

theorem total : r B.M B.M.E = d := by
  rw [r,B.M.eRk_ground,B.rank,ENat.toNat_natCast]

theorem rank_le (I : Set (Edge s)) : r B.M I ≤ d := by
  have he := (B.M.eRk_le_eRank I).trans B.rank.le
  rw [← HRank.cast] at he
  exact_mod_cast he

theorem spanning_iff (I : Set (Edge s)) : B.M.closure I = B.M.E ↔ d ≤ r B.M I := by
  constructor
  · intro hi
    have hle : r B.M B.M.E = r B.M I := congrArg ENat.toNat
      ((congrArg B.M.eRk hi).symm.trans (B.M.eRk_closure_eq I))
    rw [B.total] at hle
    exact hle.le
  · intro hi
    apply Matroid.ground_subset_closure_iff.mp
    intro a ha
    apply (mem_iff B.M ha).mpr
    exact (B.rank_le _).trans hi

def lift (h : Below B.M Q.M) (hk : d+k ≤ e) : Graphic s (d+k) where
  M := build k h
  ground := Q.ground
  rank := by
    rw [← Matroid.eRk_ground, build_ground]
    rw [← HRank.cast, ranks, Q.total,← h.ground,B.total,min_eq_right hk]
  clique F hf := Q.clique _ ((higher h k).flat hf)

theorem lift_rank (I : Set (Edge s)) :
    r (B.lift Q h hk).M I = min (r Q.M I) (r B.M I+k) := ranks h k I

theorem lift_spans (I : Set (Edge s)) :
    (B.lift Q h hk).M.closure I = (B.lift Q h hk).M.E ↔
      B.M.closure I = B.M.E ∧ d+k ≤ r Q.M I := by
  rw [spanning_iff,B.spanning_iff,lift_rank]
  omega

theorem lift_indep (I : Set (Edge s)) :
    (B.lift Q h hk).M.Indep I ↔ Q.M.Indep I ∧ I.ncard ≤ r B.M I+k :=
  build_iff h k I

end Graphic

end MatroidTests

end
end CommutingLifts
