module

public import PriceRecordUnitary.Slice

/-! At a fixed pair of word inputs, freeze all paired outputs at the
permuted record. The resulting slice has a single possible nonzero
entry, and the whole-word gate equation is now pointwise. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

def Paired (M N : J → Gate C D) (e : J → C ≃ D) : Prop :=
  ∀ j, (∀ a b, (M j).M b a ≠ 0 ↔ e j a = b) ∧
    (∀ a b, (N j).M b a ≠ 0 ↔ e j a = b)

def Separates (R : A → A → J → C) : Prop :=
  ∀ x y v w, R x y = R v w → x = v ∧ y = w

def permuted (R : A → A → J → C) (e : J → C ≃ D) (x y : A) (j : J) :=
  e j (R x y j)

variable {e : J → C ≃ D}

omit [Fintype A] in
theorem Paired.active (k : Paired M N e) (R : A → A → J → C)
    (f : A → A → UnitAddCircle) (x y : A) :
    input R f M N (permuted R e x y) (permuted R e x y) x y ≠ 0 := by
  apply mul_ne_zero (wave_ne_zero _)
  exact prod_ne_zero_iff.mpr fun j _ =>
    mul_ne_zero (((k j).1 _ _).mpr rfl) (((k j).2 _ _).mpr rfl)

omit [Fintype A] in
theorem Paired.unique (k : Paired M N e) (hr : Separates R)
    {x y v w : A} (h : input R f M N (permuted R e x y) (permuted R e x y) v w ≠ 0) :
    v = x ∧ w = y := by
  apply hr
  funext j
  apply (e j).injective
  apply ((k j).1 _ _).mp
  intro hz
  apply h
  rw [input,Matrix.of_apply,prod_eq_zero (mem_univ j),mul_zero]
  rw [permuted,hz,zero_mul]

theorem Maps.isolate (h : Maps R S f g U V M N) (k : Paired M N e)
    (hr : Separates R) (x y : A) (z w : B) :
    U.M z x * input R f M N (permuted R e x y) (permuted R e x y) x y * V.M w y =
      if S z w = permuted R e x y then wave (g z w) else 0 := by
  let p := permuted R e x y
  have ht := congrArg (fun m : Matrix B B ℂ => m z w) (h p p)
  simp only [Matrix.mul_apply,Matrix.transpose_apply,output,Matrix.of_apply,and_self] at ht
  rw [sum_eq_single_of_mem y (mem_univ _),sum_eq_single_of_mem x (mem_univ _)] at ht
  · exact ht
  · intro v _ hv
    exact mul_eq_zero_of_right _ (by_contra fun hx => hv (k.unique hr hx).1)
  · intro v _ hv
    apply mul_eq_zero_of_left
    refine sum_eq_zero fun u _ => ?_
    exact mul_eq_zero_of_right _ (by_contra fun hx => hv (k.unique hr hx).2)

theorem Maps.pointwise (h : Maps R S f g U V M N) (k : Paired M N e)
    (hr : Separates R) {x y : A} {z w : B} (hx : U.M z x ≠ 0) (hy : V.M w y ≠ 0) :
    S z w = permuted R e x y ∧
    U.M z x * input R f M N (permuted R e x y) (permuted R e x y) x y * V.M w y =
      wave (g z w) := by
  have hi := h.isolate k hr x y z w
  have he : S z w = permuted R e x y := by
    by_contra hn
    rw [ite_eq_right hn] at hi
    exact mul_ne_zero (mul_ne_zero hx (k.active R f x y)) hy hi
  rw [ite_eq_left he] at hi
  exact ⟨he,hi⟩

end PhasePrices.RecordUnitary
