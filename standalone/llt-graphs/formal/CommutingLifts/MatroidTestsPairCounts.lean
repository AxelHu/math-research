module
public import CommutingLifts.MatroidTestsPairsAt

/-!
# The mixed rook fillings realize exactly the masked inversion statistic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Polynomial Toggles Cube Cube.Vertex Bag

namespace PairsAt

variable {n s : ℕ} {I : Type*} [Fintype I] {o : OrderCode s}
    (L : PairsAt o I) (f : Fin n → I)

def descents {H : Type*} [LinearOrder H] (w : Pieces s I → H) :=
  univ.filter fun i => w (.inr (i,true)) < w (.inr (i,false))

theorem inv_core (u : Vertex n) {H : Type*} [LinearOrder H] (w : Pieces s I → H) :
    (L.core f u).inversions o (w ∘ Sum.inr) =
      hist (L.edge ∘ (Subtype.val : ↥(remaining f (descents w) u) → I)) := by
  rw [hist]
  let t := remaining f (descents w) u
  have he : (∑ i : ↥t, one (L.edge i)) =
      ∑ i, if i ∈ t then one (L.edge i) else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    exact (sum_subtype (p := (· ∈ t)) t (fun _ => Iff.rfl) (one ∘ L.edge)).symm
  refine Eq.trans ?_ he.symm
  rw [Rooks.inversions,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have ha (j : I) (b c : Bool) :
      ((L.core f u).level (i,b) = (L.core f u).level (j,c) ∧
        (L.core f u).before o (i,b) (j,c) ∧
          w (.inr (j,c)) < w (.inr (i,b))) ↔
        i = j ∧ b = false ∧ c = true ∧ live f u i ∧ w (.inr (j,c)) < w (.inr (i,b)) := by
    rw [← and_assoc, L.arrow]
    tauto
  simp only [Fintype.sum_bool, Fintype.sum_prod_type, Function.comp_apply, ha,
    Bool.true_eq_false, Bool.false_eq_true, false_and, true_and, and_false, ite_false,
    sum_const_zero, zero_add, add_zero]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · have ht : i ∈ t ↔ live f u i ∧ w (.inr (i,true)) < w (.inr (i,false)) := by
      simp [t,remaining,descents,and_comm,live]
    simp only [ht, true_and]
    rfl
  · intro j _ h
    simp [Ne.symm h]

theorem join_inv' {V W H : Type*} [Fintype V] [Fintype W] [LinearOrder H]
    (R : Rooks s V) (S : Rooks s W) (o : OrderCode s)
    (w : V ⊕ W → H) :
    (R.join S).inversions o w =
      R.inversions o (w ∘ Sum.inl) + S.inversions o (w ∘ Sum.inr) := by
  have hl (i j) := (R.separated S i j).ne
  have hr (j i) := (R.separated S i j).ne'
  simp only [Rooks.inversions, Fintype.sum_sum_type, Rooks.join, Rooks.before, Sum.elim_inl,
    Sum.elim_inr, Function.comp_apply, hl, hr, false_and, ite_false,
    sum_const_zero, add_zero, zero_add, add_right_inj]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split <;> rename_i h <;> simp [h]

theorem inv_strip (u : Vertex n) {H : Type*} [LinearOrder H] (w : Pieces s I → H) :
    (L.strip f u).inversions o w =
      hist (L.edge ∘ (Subtype.val : ↥(remaining f (descents w) u) → I)) := by
  rw [strip,join_inv',L.inv_core,add_eq_right]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right fun h => ?_
  have hi : i = j := o.injective (Fin.ext h.1)
  exact h.2.2.ne (congrArg (w ∘ Sum.inl) hi.symm)

theorem weighted {d : ℕ} (A : OnPairs s d) (u : Vertex n) {H : Type*} [LinearOrder H]
    (w : Pieces s I → H) :
    A.weight ((L.strip f u).setting o) w =
      A.masked L.edge (remaining f (descents w) u) := by
  erw [OnPairs.weight, ite_eq_left ((L.strip f u).valid o w), A.poly_tutte, A.masked_eq]
  exact A.poly_hist _ _ (((L.strip f u).multiplicities o w).trans (L.inv_strip f u w))

end PairsAt

end MatroidTests

end
end CommutingLifts
