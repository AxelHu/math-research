module
public import CommutingLifts.FusionCharactersRestore
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Option
public import Mathlib.Algebra.BigOperators.Option

/-!
# Cost comparison when one nonroot and its minimum outgoing cost are removed
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Forest

variable {ι : Type*} [Fintype ι]

def bill (A : ι → Prop) (c : ι → ι → ℤ) (f : ι → ι) :=
  ∑ i, if A i then c i (f i) else 0

def reduced (c : Option ι → Option ι → ℤ) (k : ℤ) (i j : ι) :=
  min (c (some i) (some j)) (c (some i) none + c none (some j) - k)

variable (A : ι → Prop) (c : Option ι → Option ι → ℤ) {k : ℤ} {t : ι}

/-- A minimum outgoing arc of cost k. -/
structure Cheapest (c : Option ι → Option ι → ℤ) (k : ℤ) (t : ι) : Prop where
  min : ∀ i, k ≤ c none (some i)
  eq : c none (some t) = k

theorem split_bill (F : Option ι → Option ι) :
    bill (more A) c F = c none (F none) +
      ∑ i, if A i then c (some i) (F (some i)) else 0 := by
  change (∑ i ∈ insertNone (univ : Finset ι), if more A i then c i (F i) else 0) = _
  rw [sum_insertNone]
  simp [more]
  apply sum_congr rfl
  intro i _
  by_cases h : A i <;> simp [h]

theorem credit (L R : ι → ℤ) (a : ι) (d : ℤ)
    (ha : L a ≤ R a + d) (h : ∀ i, i ≠ a → L i ≤ R i) :
    (∑ i, L i) ≤ (∑ i, R i) + d := by
  have aux (i : ι) : L i ≤ R i + (if a = i then d else 0) := by
    by_cases he : a = i
    · subst i
      simpa using ha
    · simpa [he] using h i (Ne.symm he)
  simpa [sum_add_distrib] using sum_le_sum (s := univ) (fun i _ => aux i)

variable {A c}

omit [Fintype ι] in
theorem Cheapest.direct_le (h : Cheapest c k t) (F : Option ι → Option ι) (i : ι) :
    reduced c k i (direct F t i) ≤ c (some i) (F (some i)) := by
  unfold direct
  cases he : F (some i) with
  | some j => exact min_le_left _ _
  | none =>
    refine (min_le_right _ _).trans ?_
    simp [h.eq]

theorem Cheapest.contract (h : Cheapest c k t) {F : Option ι → Option ι}
    (g : Good (more A) F) :
    ∃ f, Good A f ∧ k + bill A (reduced c k) f ≤ bill (more A) c F := by
  have step (i : ι) :
      (if A i then reduced c k i (direct F t i) else 0) ≤
      (if A i then c (some i) (F (some i)) else 0) := by
    split_ifs
    · exact h.direct_le F i
    · exact le_rfl
  have nn := g.not_loop (i := none) trivial
  obtain ⟨u,hu⟩ := Option.ne_none_iff_exists'.mp nn
  rw [split_bill,hu]
  rcases g.reroute_one hu t with done | ⟨a,ha,he,done⟩
  · exact ⟨_,done,add_le_add (h.min u) (sum_le_sum fun i _ => step i)⟩
  · refine ⟨_,done,?_⟩
    rw [bill]
    have b := credit
       (fun i => if A i then reduced c k i (reroute F t u a i) else 0)
       (fun i => if A i then c (some i) (F (some i)) else 0) a
       (c none (some u)-k) (by
         simp only [ite_eq_left ha, reroute, ite_true, he, reduced]
         omega) (by
         intro i hi
         simpa [reroute, hi] using step i)
    omega

end Forest

end FusionCharacters

end
end CommutingLifts
