module

public import PriceRecordArity.Grouped

/-! The grouped word gate is a product. Consequently its permutation
splits by word, and so do its phases. Conversely the resulting
comparison is realized by monomial gates. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

variable {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  {U : R → Gate A B} {M N : J → Gate C D}

def Witnesses (r : (R → A) → J → C) (s : (R → B) → J → D)
    (f : (R → A) → UnitAddCircle) (g : (R → B) → UnitAddCircle)
    (u : R → A ≃ B) (e : J → C ≃ D) : Prop :=
  ∃ (a : R → A → UnitAddCircle) (t : J → C → UnitAddCircle),
    (∀ x j, e j (r x j) = s (fun i => u i (x i)) j) ∧
    ∀ x, f x - g (fun i => u i (x i)) =
      ∑ i, a i (x i) + ∑ j, t j (r x j)

theorem Grouped.recover (h : Grouped r s f g (tensor U) M N)
    (hr : Function.Injective r) (hs : Function.Injective s) (ho : ∀ j c, ∃ x, r x j = c) :
    ∃ (u : R → A ≃ B) (e : J → C ≃ D),
      (∀ i, Follows (U i) (u i)) ∧ Paired M N e ∧ Witnesses r s f g u e := by
  obtain ⟨e,he⟩ := h.paired ho
  obtain ⟨u,hu⟩ := tensor_permutation U (h.deterministic he hr hs)
  choose a ha using fun i => (hu i).phases
  obtain ⟨t,ht⟩ := he.phases
  let z (x : R → A) := fun i => u i (x i)
  have hw (x : R → A) : (tensor U).M (z x) x ≠ 0 :=
    (tensor_ne ..).mpr fun i => ((hu i) _ _).mpr rfl
  refine ⟨u,e,hu,he,fun i x => -a i x,fun j c => -t j c,
    fun x j => (congrFun (h.pointwise he hr (hw x)).1 j).symm,fun x => ?_⟩
  have hp : (∑ i, a i (x i)) + (f x + ∑ j, t j (r x j)) = g (z x) := by
    apply wave_injective
    rw [wave_add,wave_add,wave_sum,wave_sum]
    simp only [ha,ht]
    exact (h.pointwise he hr (hw x)).2
  change f x - g (z x) = _
  rw [← hp,sum_neg_distrib,sum_neg_distrib]
  exact (show ∀ v a b : UnitAddCircle, v - (a + (v + b)) = -a + -b
    from fun v a b => by abel) (f x) _ _

theorem Witnesses.realize {u : R → A ≃ B} {e : J → C ≃ D}
    (h : Witnesses r s f g u e) :
    ∃ (U : R → Gate A B) (M N : J → Gate C D), Grouped r s f g (tensor U) M N := by
  obtain ⟨a,t,he,ht⟩ := h
  let U := fun i => Gate.monomial (u i) (-a i)
  let M := fun j => Gate.monomial (e j) (-t j)
  let N := fun j => Gate.monomial (e j) 0
  refine ⟨U,M,N,fun p q => ?_⟩
  funext z
  let x := fun i => (u i).symm (z i)
  have hx : (fun i => u i (x i)) = z := funext fun i => (u i).apply_symm_apply _
  rw [Matrix.mulVec,dotProduct,sum_eq_single_of_mem x (mem_univ _)]
  · have hu : (tensor U).M z x = wave (-(∑ i, a i (x i))) := by
      rw [← sum_neg_distrib,wave_sum]
      apply prod_congr rfl
      intro i _
      rw [show U i = Gate.monomial (u i) (-a i) from rfl,
        Gate.monomial_apply,ite_eq_left (congrFun hx i)]
      rfl
    have hj (j) : e j (r x j) = s z j := by rw [he,hx]
    have hv : source r f M N p q x =
        if s z = p ∧ s z = q then wave (f x) * wave (-(∑ j, t j (r x j))) else 0 := by
      have e' := input_monomial (fun w _ => r w) (fun w _ => f w) e
        (fun j => -t j) p q x x
      have hp : permuted (fun w _ => r w) e x x = s z := funext hj
      rw [hp] at e'
      simp only [Pi.neg_apply,sum_neg_distrib] at e'
      exact e'
    rw [hu,hv,target]
    split
    · rw [← wave_add,← wave_add]
      apply congrArg wave
      have ht' := ht x
      rw [hx] at ht'
      rw [sub_eq_iff_eq_add.mp ht']
      abel
    · rw [mul_zero]
  · intro y _ hy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
    have hn : (tensor U).M z y = 0 := by
      by_contra he
      have hk := (tensor_ne ..).mp he i
      exact hk (by
        unfold U
        rw [Gate.monomial_apply,ite_eq_right (fun h => hi ((u i).eq_symm_apply.mpr h))])
    rw [hn,zero_mul]

end PhasePrices.RecordArity
