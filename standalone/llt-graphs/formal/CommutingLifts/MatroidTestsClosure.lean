module
public import CommutingLifts.MatroidTestsEdges

/-!
# The partition closure operator attached to a quotient matroid
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace Graphic

variable {s d : ℕ} (A : Graphic s d)

abbrev Node := {p : Part s // A.M.IsFlat (edges p)}

instance nodes : Fintype A.Node := by
  have := partitions_finite s
  exact Fintype.ofFinite _

instance top : OrderTop A.Node := Subtype.orderTop (by
  rw [← A.ground]
  exact A.M.ground_isFlat)

instance meet : SemilatticeInf A.Node := Subtype.semilatticeInf (by
  intro p q hp hq
  apply Matroid.isFlat_iff_closure_eq.mpr
  rw [edges_meet]
  refine le_antisymm ?_ (A.M.subset_closure _ (Set.inter_subset_left.trans (A.toOnPairs.inside p)))
  exact Set.subset_inter
    ((A.M.closure_mono Set.inter_subset_left).trans hp.closure.le)
    ((A.M.closure_mono Set.inter_subset_right).trans hq.closure.le))

def close (p : Part s) : A.Node :=
  let h := A.clique _ (A.M.isFlat_closure (edges p))
  ⟨h.choose, by rw [h.choose_spec]; exact A.M.isFlat_closure _⟩

theorem closure_eq (p : Part s) : edges (A.close p).val = A.M.closure (edges p) :=
  (A.clique _ (A.M.isFlat_closure (edges p))).choose_spec

theorem gc : GaloisConnection A.close (fun a : A.Node => a.val) := by
  intro p a
  change (A.close p).val ≤ a.val ↔ p ≤ a.val
  rw [← edges_le, ← edges_le, A.closure_eq]
  exact ⟨fun h => (A.M.subset_closure _ (A.toOnPairs.inside p)).trans h,
    fun h => (A.M.closure_mono h).trans a.prop.closure.le⟩

theorem fixed (a : A.Node) : A.close a.val = a := by
  apply Subtype.ext
  apply edges_inj
  rw [A.closure_eq, a.prop.closure]

theorem reaches (p : Part s) : A.close p = ⊤ ↔ A.M.closure (edges p) = A.M.E := by
  rw [← A.closure_eq, A.ground]
  exact ⟨fun h => h ▸ rfl, fun he => Subtype.ext (edges_inj he)⟩

def size (a : A.Node) : ℕ := (A.M.eRk (edges a.val)).toNat

theorem bound (a : A.Node) : A.size a ≤ d := by
  exact ENat.toNat_le_of_le_natCast ((A.M.eRk_le_eRank _).trans A.rank.le)

theorem strict : StrictMono A.size := by
  intro a b hab
  have hle : edges a.val ⊆ edges b.val := edges_le.mpr hab.le
  have hfin := A.M.isRkFinite_of_finite (Set.toFinite (edges b.val))
  have hn := ENat.natCast_toNat_eq_self.mpr hfin.eRk_lt_top.ne
  by_contra! h
  have he : A.M.eRk (edges b.val) ≤ A.M.eRk (edges a.val) := by
    rw [← hn]
    exact (Nat.cast_le.mpr h).trans (ENat.natCast_toNat_le_self _)
  have ha := A.M.isRkFinite_of_finite (Set.toFinite (edges a.val))
  have hc := ha.closure_eq_closure_of_subset_of_eRk_ge_eRk hle he
  rw [a.prop.closure, b.prop.closure] at hc
  exact hab.ne (Subtype.ext (edges_inj hc))

end Graphic

end MatroidTests

end
end CommutingLifts
