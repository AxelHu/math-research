module
public import CommutingLifts.MatroidTestsCompletion
public import CommutingLifts.MatroidTestsResponse

/-!
# A bound on transversal rank gaps preserves every mixed numerator
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions HRank Cube Collisions

namespace Groups

variable {s n d e k : ℕ} (T : Groups s n) (B : Graphic s d) (Q : Graphic s e)
    (h : Below B.M Q.M)

/-- Along every transversal the rank increases by at least k. -/
def Gap (k : ℕ) : Prop :=
  ∀ x, T.transversal x → height B x + k ≤ height Q x

/-- Constant nullity is tested on transversals only. -/
def Nullity (k : ℕ) : Prop :=
  ∀ x, T.transversal x → height B x + k = n

include h in
theorem rank_gap (hg : T.Gap B Q k) : d + k ≤ e := by
  obtain ⟨x,hx⟩ := T.exists_choice
  have hu := h.gap (T.included B hx)
  rw [B.total,h.ground,Q.total] at hu
  have hl : r B.M (Set.range x) + k ≤ r Q.M (Set.range x) := hg x hx
  omega

theorem hit_iff (hk : d+k ≤ e) (hg : T.Gap B Q k) (π : Part s) (hp : T.Hit π) :
    B.close π = ⊤ ↔ (B.lift Q h hk).close π = ⊤ := by
  rw [B.reaches,(B.lift Q h hk).reaches,B.lift_spans]
  refine (and_iff_left_of_imp ?_).symm
  intro hB
  obtain ⟨x,hx,hsub⟩ := T.contains hp
  have hl : r B.M (Set.range x)+k ≤ r Q.M (Set.range x) := hg x hx
  have := h.gap hsub
  rw [B.spanning_iff] at hB
  omega

theorem lift_ready (hk : d+k ≤ e) (hq : T.Independent Q) (ht : T.Nullity B k) :
    T.Independent (B.lift Q h hk) := by
  intro x hx
  rw [B.lift_indep]
  refine ⟨hq x hx,?_⟩
  have he := T.count hx
  rw [← Set.coe_ncard_eq_encard] at he
  have hh : (Set.range x).ncard = n := by exact_mod_cast he
  rw [hh]
  exact (ht x hx).ge

theorem nullity_gap (hq : T.Independent Q) (ht : T.Nullity B k) : T.Gap B Q k := by
  intro x hx
  have he := T.count hx
  rw [← Set.coe_ncard_eq_encard] at he
  rw [ht x hx,(count_height Q x).mpr (hq x hx)]
  exact_mod_cast he.ge

end Groups

end MatroidTests

end
end CommutingLifts
