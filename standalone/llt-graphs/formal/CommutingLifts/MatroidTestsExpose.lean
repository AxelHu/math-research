module
public import CommutingLifts.MatroidTestsGroups

/-!
# A direction missed by each long flat chain
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Chains

namespace Groups

variable {s d n h : ℕ} (T : Groups s n) (A : Graphic s d)

theorem rank_floor (hl : T.Lower A h) (a : A.Node)
    (hm : ∀ i, ¬Disjoint (T.group i) (edges a.val)) :
    h ≤ A.family.rank a := by
  choose x hx hx' using fun i => Set.not_disjoint_iff.mp (hm i)
  have he : Set.range x ⊆ edges a.val := by
    rintro _ ⟨i,rfl⟩
    exact hx' i
  have ha := (hl x hx).trans (A.M.eRk_mono he)
  have hf := (A.M.isRkFinite_of_finite (Set.toFinite (edges a.val))).eRk_lt_top.ne
  change h ≤ (A.M.eRk (edges a.val)).toNat
  simpa using ENat.toNat_le_toNat ha hf

/-- The missing direction may vary with the chain, and even with the
first flat among chains in one row. -/
theorem exposed (hl : T.Lower A h) {j : ℕ} (l : Cell A.Node (j+1)) (hj : d < j+h) :
    ∃ i, Disjoint (T.group i) (edges (A.family.label (l.val.headD ⊤))) := by
  by_contra! hm
  have ha := T.rank_floor A hl (l.val.headD ⊤) hm
  have hmin : ∀ a ∈ l.val, h ≤ A.family.rank a := by
    intro a hmem
    apply ha.trans
    apply A.family.strict.monotone
    have hp : l.val.Pairwise (· ≤ ·) := l.prop.2.1.imp (fun e => e.le)
    cases hh : l.val with
    | nil => exact (l.prop.nonempty hh).elim
    | cons b t =>
      rw [hh] at hp hmem
      exact hp.rel_head hmem
  have hb := (A.family.length_bound l.val l.prop.2.1 h hmin).resolve_right l.prop.nonempty
  rw [l.prop.1] at hb
  omega

end Groups

end MatroidTests

end
end CommutingLifts
