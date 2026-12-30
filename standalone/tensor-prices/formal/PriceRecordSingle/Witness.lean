module

public import PriceRecordSingle.Support

/-! Recover the complete-word gates and the scalar phase equation.
The target readouts separate words, but source separation is a
consequence of the comparison and need not be assumed. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordUnitary PhasePrices.RecordArity Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {M : J → Gate C D} {e : J → C ≃ D}

section Group

variable {r : A → J → C} {s : B → J → D}
  {f : A → UnitAddCircle} {g : B → UnitAddCircle} {V : Gate A B}

theorem Grouped.coefficient (h : Grouped r s f g V M) (hs : Function.Injective s)
    (x : A) (z : B) :
    source r f M (s z) x = star (V.M z x) * wave (g z) := by
  rw [h.undo,Matrix.mulVec,dotProduct,sum_eq_single_of_mem z (mem_univ _)]
  · simp [target]
  · intro w _ hw
    simp [target,hs.ne hw]

theorem Grouped.word (h : Grouped r s f g V M)
    (hs : Function.Injective s) (he : Occupied r M e)
    {x : A} {z : B} (hv : V.M z x ≠ 0) : s z = fun j => e j (r x j) := by
  have hx : source r f M (s z) x ≠ 0 := by
    rw [h.coefficient hs]
    exact mul_ne_zero (star_ne_zero.mpr hv) (wave_ne_zero _)
  have hp := prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
  exact funext fun j => ((he j x _).mp (hp j (mem_univ _))).symm

omit [Fintype A] [Fintype J] in
theorem Occupied.phases (he : Occupied r M e) :
    ∃ t : J → C → UnitAddCircle, ∀ j x,
      wave (t j (r x j)) = (M j).M (e j (r x j)) (r x j) := by
  have ht (j : J) (c : C) : ∃ u, ∀ x, r x j = c →
      wave u = (M j).M (e j (r x j)) (r x j) := by
    by_cases hc : ∃ x, r x j = c
    · obtain ⟨x,rfl⟩ := hc
      obtain ⟨u,hu⟩ := (M j).single_column (a := r x j) (b := e j (r x j))
        (fun d hd => ((he j x d).mp hd).symm)
      exact ⟨u,fun y hy => by rw [hy,hu]⟩
    exact ⟨0,fun x hx => (hc ⟨x,hx⟩).elim⟩
  choose t hw using ht
  exact ⟨t,fun j x => hw j _ x rfl⟩

end Group

variable {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  {U : R → Gate A B} {u : R → A ≃ B}

theorem Grouped.words (h : Grouped r s f g (tensor U) M)
    (hs : Function.Injective s) (he : Occupied r M e) :
    ∃ u : R → A ≃ B, ∀ i, Follows (U i) (u i) :=
  tensor_permutation U fun _ _ _ hz hw =>
    hs ((h.word hs he hz).trans (h.word hs he hw).symm)

theorem Grouped.witnesses (h : Grouped r s f g (tensor U) M)
    (hs : Function.Injective s) (he : Occupied r M e) (hu : ∀ i, Follows (U i) (u i)) :
    Witnesses r s f g u e := by
  let z (x : R → A) := fun i => u i (x i)
  have hw (x : R → A) : (tensor U).M (z x) x ≠ 0 :=
    (tensor_ne ..).mpr fun i => ((hu i) _ _).mpr rfl
  have hz (x : R → A) : s (z x) = fun j => e j (r x j) := h.word hs he (hw x)
  choose a ha using fun i => (hu i).phases
  obtain ⟨t,ht⟩ := he.phases
  refine ⟨fun i x => -a i x,fun j c => -t j c,
    fun x j => (congrFun (hz x) j).symm,fun x => ?_⟩
  have hv := congrFun (h (s (z x))) (z x)
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem x (mem_univ _)] at hv
  · have hp : (∑ i, a i (x i)) + (f x + ∑ j, t j (r x j)) = g (z x) := by
      apply wave_injective
      rw [wave_add,wave_add,wave_sum,wave_sum]
      simp only [ha,ht]
      simpa only [target,ite_true,source,hz,tensor,Matrix.of_apply] using hv
    change f x - g (z x) = _
    rw [← hp,sum_neg_distrib,sum_neg_distrib]
    exact (show ∀ v a b : UnitAddCircle, v - (a + (v + b)) = -a + -b
      from fun v a b => by abel) (f x) _ _
  intro y _ hy
  have hn : (tensor U).M (z x) y = 0 := by
    by_contra ht
    exact hy (funext fun i => (u i).injective (((hu i) _ _).mp ((tensor_ne ..).mp ht i)))
  rw [hn,zero_mul]

theorem Grouped.recover [DecidableEq J] (h : Grouped r s f g (tensor U) M)
    (hs : Function.Injective s) (hd : Erasure s) :
    ∃ (u : R → A ≃ B) (e : J → C ≃ D),
      (∀ i, Follows (U i) (u i)) ∧ Occupied r M e ∧ Witnesses r s f g u e := by
  obtain ⟨e,he⟩ := h.occupied hd
  obtain ⟨u,hu⟩ := h.words hs he
  exact ⟨u,e,hu,he,h.witnesses hs he hu⟩

end PhasePrices.RecordSingle
