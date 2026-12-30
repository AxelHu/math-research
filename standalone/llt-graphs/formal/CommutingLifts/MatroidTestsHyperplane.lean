module
public import CommutingLifts.MatroidTestsEdges

/-!
# Witnessing a missing edge by a basis of a hyperplane
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions

namespace OnPairs

variable {s d : ℕ} (A : OnPairs s d)

/-- The triangle criterion includes the cases of one or two colors. -/
theorem cliques {H : Set (Edge s)} (hH : H ⊆ A.M.E)
    (hc : ∀ a b c, s(a,c) ∈ H → s(a,b) ∈ H → b ≠ c → s(b,c) ∈ H) :
    ∃ p, edges p = H := by
  let p : Part s := {
    r := fun x y => x = y ∨ s(x,y) ∈ H
    iseqv := by
      constructor
      · exact fun _ => .inl rfl
      · rintro a b (rfl|h)
        · exact .inl rfl
        · exact .inr (Sym2.eq_swap ▸ h)
      · rintro a b c (rfl|h) k
        · exact k
        rcases k with rfl|k
        · exact .inr h
        exact or_iff_not_imp_left.mpr (hc b a c k (by rw [Sym2.eq_swap]; exact h)) }
  refine ⟨p, ?_⟩
  ext e
  induction e using Sym2.inductionOn with
  | mk a b =>
    change (a ≠ b ∧ (a = b ∨ s(a,b) ∈ H)) ↔ s(a,b) ∈ H
    rw [A.ground] at hH
    exact ⟨fun h => h.2.resolve_left h.1, fun h => ⟨(hH h).1, .inr h⟩⟩

theorem base_size {B : Set (Edge s)} (hB : A.M.IsBase B) : B.ncard = d := by
  have he := hB.encard_eq_eRank.trans A.rank
  rw [← Set.coe_ncard_eq_encard] at he
  exact_mod_cast he

theorem hyperplane {H : Set (Edge s)} (hH : A.M.IsFlat H)
    {g : Edge s} (hg : g ∈ A.M.E) (hn : g ∉ H) :
    ∃ B : Finset (Edge s), B.card + 1 = d ∧ (B : Set _) ⊆ A.M.E ∧
      H ⊆ A.M.closure B ∧ A.M.closure B ≠ A.M.E ∧
      A.M.closure (insert g (B : Set _)) = A.M.E := by
  obtain ⟨I,hI⟩ := A.M.exists_isBasis H hH.subset_ground
  have hc : A.M.closure I = H := hI.closure_eq_closure.trans hH.closure
  obtain ⟨hi,hni⟩ := (hI.indep.notMem_closure_iff hg).mp (by rwa [hc])
  obtain ⟨J,hJ,hsub⟩ := hi.exists_isBase_superset
  have hj : g ∈ J := hsub (Set.mem_insert _ _)
  let B := J \ {g}
  have hle : I ⊆ B := fun i h => ⟨hsub (Set.mem_insert_of_mem _ h), fun hh =>
    hni ((show i = g from hh) ▸ h)⟩
  refine ⟨B.toFinset, ?_, ?_⟩
  · rw [Set.toFinset_card, Set.fintypeCard_eq_ncard, Set.ncard_sdiff_singleton_of_mem hj,
      A.base_size hJ]
    have hp : 0 < J.ncard := by
      rw [← Set.fintypeCard_eq_ncard]
      exact Fintype.card_pos_iff.mpr ⟨⟨g,hj⟩⟩
    rw [A.base_size hJ] at hp
    omega
  rw [Set.coe_toFinset]
  refine ⟨fun _ h => hJ.subset_ground h.1, hc ▸ A.M.closure_mono hle, ?_, ?_⟩
  · intro he
    exact hJ.indep.notMem_closure_sdiff_of_mem hj (he.symm ▸ hg)
  · rw [show insert g B = J by rw [show B = J \ {g} from rfl, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem hj], hJ.closure_eq]

end OnPairs

end MatroidTests

end
end CommutingLifts
