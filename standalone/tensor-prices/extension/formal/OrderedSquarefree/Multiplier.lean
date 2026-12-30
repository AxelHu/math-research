module

public import OrderedSquarefree.Average

@[expose] public section

/-!
# A direct integral bound on the product obstruction

At each step one column is added in two ways. Apply the induction
hypothesis to the kernel sum after moving that column to the sliced
part. Apply it separately to the original vector with the column
removed and take differences to restore it. The two contributions
add to the kernel size times the original multiple. No denominators
and no commutation of averaging operators are needed.
-/

noncomputable section
namespace OrderedPhases.Squarefree

open Finset

variable {I X B : Type*} [Fintype X] [Fintype B] [Nonempty X] [Group B]
    {D E : I → Type*} [∀ i, Group (E i)]
    {L : ∀ i, X → D i} (R : ∀ i, B →* E i)

def multiplier (t : Finset I) := ∏ i ∈ t, (kernelSet (R i)).card

lemma multiplier_dvd (t : Finset I) : multiplier R t ∣ Fintype.card B ^ t.card := by
  simpa [multiplier] using prod_dvd_prod_of_dvd (s := t)
    (fun i => (kernelSet (R i)).card) (fun _ => Fintype.card B)
    (fun i _ => kernel_dvd (R i))

omit [Nonempty X] in
lemma gain [DecidableEq I] (i : I) (s : Finset I) (z : X × B → ℤ) (n : ℕ)
    (hz : n • z ∈ words (combined L R) s)
    (ha : n • average (R i) z ∈ words (combined L R) (insert i s)) :
    ((kernelSet (R i)).card * n) • z ∈ words (combined L R) (insert i s) := by
  let K := words (combined L R) (insert i s)
  have hsum : ∑ u ∈ kernelSet (R i), (n • z - translate u (n • z)) ∈ K :=
    K.sum_mem fun u hu => difference hz i u ((mem_kernelSet _ _).mp hu)
  rw [sum_sub_distrib, sum_const] at hsum
  simp only [map_nsmul, Finset.sum_nsmul] at hsum
  rw [mul_smul]
  unfold average at ha
  simpa only [sub_add_cancel] using K.add_mem hsum ha

theorem integrate [DecidableEq I] (hl : CompleteTable L) (s t : Finset I) (z : X × B → ℤ)
    (ht : (∑ x, z x) = 0) (hs : Sliced L s z) (hb : Balanced (combined L R) t z) :
    multiplier R t • z ∈ words (combined L R) (s ∪ t) := by
  classical
  induction t using Finset.induction_on generalizing s z with
  | empty => simpa [multiplier, combined] using by_slices hl (fun i => R i) ht hs
  | @insert i t hi ih =>
    have h : Balanced (combined L R) t z := fun j hj => hb j (mem_insert_of_mem hj)
    have hs' : Sliced L (insert i s) (average (R i) z) := by
      intro b j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact slice_one hb (mem_insert_self _ _) b
      exact hs.average (R i) b j hj
    have ha := ih (insert i s) _ (total_average _ ht) hs' (h.average (R i))
    rw [insert_union] at ha
    rw [union_insert, multiplier, prod_insert hi]
    exact gain R i _ _ _ (ih s z ht hs h) ha

theorem multiply (hl : CompleteTable L) (s : Finset I) (z : X × B → ℤ)
    (ht : (∑ x, z x) = 0) (hb : Balanced (combined L R) s z) :
    multiplier R s • z ∈ words (combined L R) s := by
  classical
  have he : Sliced L ∅ z := fun _ _ h => (Finset.notMem_empty _ h).elim
  simpa using integrate R hl ∅ s z ht he hb

end OrderedPhases.Squarefree
