module

public import PriceRecordArity.Paired

/-! Equivalence of original doubled-letter states and their support
criterion, for any code detecting one erased position. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {J A B C D : Type*} [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : A → J → C} {s : B → J → D} {f : A → UnitAddCircle} {g : B → UnitAddCircle}
  {M N : J → Gate C D}

def Agreement (r : A → J → C) (s : B → J → D)
    (f : A → UnitAddCircle) (g : B → UnitAddCircle) : Prop :=
  ∃ (u : A ≃ B) (e : J → C ≃ D) (t : J → C → UnitAddCircle),
    (∀ x, s (u x) = perm e (r x)) ∧
    ∀ x, f x - g (u x) = ∑ j, t j (r x j)

theorem Plain.agrees (h : Plain r s f g M N) (hr : Function.Injective r)
    (hs : Function.Injective s) (hs' : Erasure s) (ho : ∀ j c, ∃ x, r x j = c)
    (hc : Fintype.card A = Fintype.card B) : Agreement r s f g := by
  obtain ⟨e,he⟩ := h.common hr hs' ho
  have hm := follows_tensor (M := M) (e := e) fun j => (he j).1
  have hn := follows_tensor (M := N) (e := e) fun j => (he j).2
  choose u hu using fun x => h.in_code hr x (perm e (r x)) (fun j => ((he j).2 _ _).mpr rfl)
  have hi : Function.Injective u := fun x y hxy =>
    hr ((perm e).injective ((hu x).symm.trans ((congrArg s hxy).trans (hu y))))
  let v := Equiv.ofBijective u ((Fintype.bijective_iff_injective_and_card u).mpr ⟨hi,hc⟩)
  obtain ⟨t,ht⟩ := he.phases
  refine ⟨v,e,fun j c => -t j c,hu,fun x => ?_⟩
  have hp : f x + ∑ j, t j (r x j) = g (u x) := by
    apply wave_injective
    have hq := plain_entry hm hn (diagonal r f) (r x) (r x)
    unfold Plain at h
    rw [h,diagonal_at hr,ite_eq_left rfl,← hu x,diagonal_at hs,ite_eq_left rfl,hu] at hq
    rw [wave_add,wave_sum]
    simp only [ht]
    rw [← paired_diagonal (e := e),← mul_assoc,mul_comm (wave _)]
    exact hq.symm
  change f x - g (u x) = _
  rw [← hp,sum_neg_distrib,sub_add_eq_sub_sub,sub_self,zero_sub]

theorem Agreement.realize (h : Agreement r s f g) :
    ∃ M N : J → Gate C D, Plain r s f g M N := by
  obtain ⟨u,e,t,hu,ht⟩ := h
  let M := fun j => Gate.monomial (e j) (-t j)
  let N := fun j => Gate.monomial (e j) 0
  have hm : Follows (tensor M) (perm e) := by
    apply follows_tensor
    intro j x y
    simp [M, Gate.monomial_apply, wave_ne_zero]
  have hn : Follows (tensor N) (perm e) := by
    apply follows_tensor
    intro j x y
    simp [N, Gate.monomial_apply]
  refine ⟨M,N,?_⟩
  apply Matrix.ext
  intro z w
  obtain ⟨p,rfl⟩ := (perm e).surjective z
  obtain ⟨q,rfl⟩ := (perm e).surjective w
  rw [plain_entry hm hn,diagonal,diagonal,Matrix.of_apply,Matrix.of_apply,mul_sum,sum_mul,
    ← Equiv.sum_comp u]
  refine sum_congr rfl fun x _ => ?_
  simp only [hu,(perm e).injective.eq_iff]
  split
  next hx =>
    obtain ⟨rfl,rfl⟩ := hx
    rw [mul_comm _ (wave _),mul_assoc,paired_diagonal]
    simp only [M,N,Gate.monomial_apply,ite_true,Pi.zero_apply,wave_zero,mul_one,Pi.neg_apply,
      ← wave_sum,sum_neg_distrib,← wave_add,← ht]
    rw [← sub_eq_add_neg,sub_sub_cancel]
  next => rw [mul_zero,zero_mul]

end PhasePrices.RecordArity
