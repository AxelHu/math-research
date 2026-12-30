module
public import RankTransport.Charge

/-!
# A point concentration bound for sums of independent variables

In each original random variable, any number of independent pairs may
be charged simultaneously. The output space can have arbitrarily
large cardinality.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {K V E J : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma choose_modes [Fintype V] (A : Submodule K V) (P : V → ℝ) :
    ∃ m : V → V, (∀ x, P x ≤ P (m x)) ∧ (∀ x, m x - x ∈ A) ∧
      (∀ x y, y - x ∈ A → m x = m y) ∧ ∀ x, m x = m (m x) := by
  let C (x : V) := univ.filter (fun y => y - x ∈ A)
  have hc (x : V) : x ∈ C x := by simp [C]
  have hn (x : V) : (C x).Nonempty := ⟨x,hc x⟩
  choose g hg using fun (s : Finset V) (h : s.Nonempty) => exists_max_image s P h
  let m (x : V) := g (C x) (hn x)
  have hm (x : V) : m x - x ∈ A := (mem_filter.mp (hg _ (hn x)).1).2
  have he (x y : V) (h : y - x ∈ A) : m x = m y := by
    have hs : C x = C y := by
      ext z
      simp only [C, mem_filter, mem_univ, true_and]
      constructor
      · intro hz; simpa using A.sub_mem hz h
      · intro hz; simpa using A.add_mem hz h
    unfold m; congr 1
  exact ⟨m,(fun x => (hg _ (hn x)).2 x (hc x)), hm, he, fun x => he x _ (hm x)⟩

/-- The span of differences in a single original variable. -/
def piece (K : Type*) [Field K] [Module K V] (d : E → V) (slot : E → J) (j : J) :=
  span K (d '' {e | slot e = j})

lemma independent_sum [Fintype J] (d : E → V) (hi : LinearIndependent K d)
    (slot : E → J) (a : J → V) (hm : ∀ j, a j ∈ piece K d slot j)
    (hz : ∑ j, a j = 0) : ∀ j, a j = 0 := by
  classical
  intro j
  let U := span K (d '' {e | slot e ≠ j})
  have hd : Disjoint (piece K d slot j) U :=
    hi.disjoint_span_image (Set.disjoint_left.mpr fun _ h g => g h)
  have hmem : (∑ i ∈ univ.erase j, a i) ∈ U := by
    apply Submodule.sum_mem
    intro i hi
    have hs : piece K d slot i ≤ U := by
      apply span_mono
      apply Set.image_mono
      intro e h
      show slot e ≠ j
      exact (show slot e = i from h).symm ▸ (mem_erase.mp hi).1
    exact hs (hm i)
  have he := (add_sum_erase univ a (mem_univ j)).trans hz
  exact (Submodule.disjoint_def.mp hd) _ (hm j)
    (by rw [eq_neg_of_add_eq_zero_left he]; exact U.neg_mem hmem)

/-- Encoding successful words by their class representatives. -/
lemma encode_success [Fintype J] (d : E → V) (hi : LinearIndependent K d)
    (slot : E → J) (m : J → V → V)
    (hm : ∀ j x, m j x - x ∈ piece K d slot j)
    (z : V) :
    Set.InjOn (fun x : J → V => fun j => m j (x j)) {x | ∑ j, x j = z} := by
  intro x hx y hy he
  have hz : ∑ j, (x j - y j) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact (show (∑ j, x j) = z from hx).trans (show (∑ j, y j) = z from hy).symm
  apply funext
  intro j
  refine sub_eq_zero.mp (independent_sum d hi slot _ ?_ hz j)
  intro i
  have h : m i (x i) = m i (y i) := congrFun he i
  have ha := hm i (x i)
  rw [h] at ha
  simpa using (piece K d slot i).sub_mem (hm i (y i)) ha

theorem bound_by_modes [Fintype J] [DecidableEq J] [Fintype V]
    (P : J → V → ℝ) (hp : ∀ j x, 0 ≤ P j x)
    (m : J → V → V) (hmax : ∀ j x, P j x ≤ P j (m j x))
    (hfix : ∀ j x, m j x = m j (m j x)) (z : V)
    (hinj : Set.InjOn (fun x : J → V => fun j => m j (x j)) {x | ∑ j, x j = z}) :
    (∑ x : J → V, if (∑ j, x j) = z then ∏ j, P j (x j) else 0) ≤
      ∏ j, ∑ y, if y = m j y then P j y else 0 := by
  classical
  let f := fun x : J → V => fun j => m j (x j)
  let W (j : J) (y : V) := if y = m j y then P j y else 0
  let D := univ.filter (fun x : J → V => (∑ j, x j) = z)
  have hD : Set.InjOn f D := fun x hx y hy he =>
    hinj (mem_filter.mp hx).2 (mem_filter.mp hy).2 he
  rw [← sum_filter, Fintype.prod_sum W]
  calc
    _ ≤ ∑ x ∈ D, ∏ j, W j (f x j) := by
      refine sum_le_sum fun x _ => prod_le_prod₀ (fun j _ => hp j _) ?_
      intro j _
      change P j (x j) ≤ if m j (x j) = m j (m j (x j)) then P j (m j (x j)) else 0
      rw [ite_eq_left (hfix j (x j))]
      exact hmax j (x j)
    _ = ∑ y ∈ D.image f, ∏ j, W j (y j) := (sum_image (f := fun y : J → V => ∏ j, W j (y j)) hD).symm
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ =>
        prod_nonneg fun j _ => ?_)
      unfold W
      split
      · exact hp j _
      · exact le_rfl

end
end PhasePrices.RankTransport
