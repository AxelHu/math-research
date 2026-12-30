module

public import PriceRecordUnitary.Recover

/-! Realization by explicit unitaries. The first site of each duplicated
letter carries the correcting phase and the other site is a permutation.
This direction needs neither separation nor surjectivity of the records. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

theorem Gate.sandwich (u v : A ≃ B) (a c : A → UnitAddCircle)
    (T : Matrix A A ℂ) (x y : A) :
    ((Gate.monomial u a).M * T * (Gate.monomial v c).Mᵀ) (u x) (v y) =
      wave (a x) * T x y * wave (c y) := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem y (mem_univ _)]
  · rw [Matrix.mul_apply,sum_eq_single_of_mem x (mem_univ _)]
    · simp [Gate.monomial_apply]
    · intro z _ hz
      simp [Gate.monomial_apply,hz]
  · intro w _ hw
    simp [Gate.monomial_apply,hw]

omit [Fintype A] in
theorem input_monomial (R : A → A → J → C) (f : A → A → UnitAddCircle)
    (e : J → C ≃ D) (t : J → C → UnitAddCircle) (p q : J → D) (x y : A) :
    input R f (fun j => Gate.monomial (e j) (t j))
      (fun j => Gate.monomial (e j) 0) p q x y =
      if permuted R e x y = p ∧ permuted R e x y = q
      then wave (f x y) * wave (∑ j, t j (R x y j)) else 0 := by
  rw [input,Matrix.of_apply]
  split
  next h =>
    rw [← h.1,← h.2,wave_sum]
    simp only [Gate.monomial_apply,permuted,ite_true,Pi.zero_apply,wave_zero,mul_one]
  next h =>
    rw [mul_eq_zero]
    right
    by_contra hn
    have he (j) := mul_ne_zero_iff.mp (prod_ne_zero_iff.mp hn j (mem_univ _))
    apply h
    constructor
    · funext j
      by_contra hj
      exact (he j).1 (ite_eq_right hj)
    · funext j
      by_contra hj
      exact (he j).2 (ite_eq_right hj)

def Equivalent (R : A → A → J → C) (S : B → B → J → D)
    (f : A → A → UnitAddCircle) (g : B → B → UnitAddCircle) : Prop :=
  ∃ (U V : Gate A B) (M N : J → Gate C D), Maps R S f g U V M N

theorem Witness.realize {u v : A ≃ B} {e : J → C ≃ D} (h : Witness R S f g u v e) :
    Equivalent R S f g := by
  obtain ⟨hs,a,c,t,h⟩ := h
  refine ⟨Gate.monomial u (-a),Gate.monomial v (-c),
    fun j => Gate.monomial (e j) (-t j),fun j => Gate.monomial (e j) 0,?_⟩
  intro p q
  apply Matrix.ext
  intro z w
  obtain ⟨x,rfl⟩ := u.surjective z
  obtain ⟨y,rfl⟩ := v.surjective w
  rw [Gate.sandwich,input_monomial,output,Matrix.of_apply,hs]
  split
  · simp only [Pi.neg_apply,sum_neg_distrib,← wave_add]
    apply congrArg wave
    rw [sub_eq_iff_eq_add.mp (h x y)]
    exact (show ∀ a c t s : UnitAddCircle, -a + (a + c + t + s + -t) + -c = s
      from fun a c t s => by abel) (a x) (c y) (∑ j, t j (R x y j)) (g (u x) (v y))
  · rw [mul_zero,zero_mul]

theorem equivalent_iff (hr : Separates R) (hs : Separates S)
    (ho : ∀ j c, ∃ x y, R x y j = c) :
    Equivalent R S f g ↔ ∃ (u v : A ≃ B) (e : J → C ≃ D), Witness R S f g u v e := by
  constructor
  · rintro ⟨U,V,M,N,h⟩
    obtain ⟨u,v,e,_,_,_,hw⟩ := h.recover hr hs ho
    exact ⟨u,v,e,hw⟩
  · rintro ⟨u,v,e,h⟩
    exact h.realize

end PhasePrices.RecordUnitary
