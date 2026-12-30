module

public import PriceRecordSingle.Witness

/-! Explicit gates implementing a support permutation and its phases.
This direction needs neither surjectivity nor an erasure condition. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordUnitary PhasePrices.RecordArity Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  {u : R → A ≃ B} {e : J → C ≃ D}

theorem monomial_follows (e : A ≃ B) (t : A → UnitAddCircle) :
    Follows (Gate.monomial e t) e := by
  intro x z
  rw [Gate.monomial_apply]
  split
  · exact iff_of_true (wave_ne_zero _) (by assumption)
  exact iff_of_false (not_not.mpr rfl) (by assumption)

theorem realize (h : Witnesses r s f g u e) :
    ∃ (U : R → Gate A B) (M : J → Gate C D),
      (∀ i, Follows (U i) (u i)) ∧ (∀ j, Follows (M j) (e j)) ∧
      Grouped r s f g (tensor U) M := by
  obtain ⟨a,t,he,ht⟩ := h
  let U := fun i => Gate.monomial (u i) (-a i)
  let M := fun j => Gate.monomial (e j) (-t j)
  have hu (i) : Follows (U i) (u i) := monomial_follows _ _
  have hm (j) : Follows (M j) (e j) := monomial_follows _ _
  refine ⟨U,M,hu,hm,fun p => ?_⟩
  funext z
  let x := fun i => (u i).symm (z i)
  have hx : (fun i => u i (x i)) = z := funext fun i => (u i).apply_symm_apply _
  have hj (j : J) : e j (r x j) = s z j := by rw [he,hx]
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem x (mem_univ _)]
  · by_cases hp : s z = p
    · subst p
      have ha : (tensor U).M z x = wave (-(∑ i, a i (x i))) := by
        rw [← sum_neg_distrib,wave_sum]
        apply prod_congr rfl
        intro i _
        rw [show U i = Gate.monomial (u i) (-a i) from rfl,
          Gate.monomial_apply,ite_eq_left (congrFun hx i)]
        rfl
      have hb : source r f M (s z) x = wave (f x) * wave (-(∑ j, t j (r x j))) := by
        rw [source,← sum_neg_distrib,wave_sum]
        congr 1
        apply prod_congr rfl
        intro j _
        rw [show M j = Gate.monomial (e j) (-t j) from rfl,
          Gate.monomial_apply,ite_eq_left (hj j)]
        rfl
      rw [ha,hb,target,ite_eq_left rfl,← wave_add,← wave_add]
      apply congrArg wave
      have heq := ht x
      rw [hx] at heq
      rw [sub_eq_iff_eq_add.mp heq]
      abel
    obtain ⟨j,hj'⟩ := Function.ne_iff.mp hp
    have hn : (M j).M (p j) (r x j) = 0 :=
      not_ne_iff.mp fun h' => hj' ((hj j).symm.trans ((hm j _ _).mp h'))
    rw [source,prod_eq_zero (mem_univ j) hn,mul_zero,mul_zero,target,ite_eq_right hp]
  intro y _ hy
  have hn : (tensor U).M z y = 0 := by
    by_contra h'
    exact hy (funext fun i => (u i).eq_symm_apply.mpr ((hu i _ _).mp ((tensor_ne ..).mp h' i)))
  rw [hn,zero_mul]

end PhasePrices.RecordSingle
