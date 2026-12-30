module

public import PriceRecordUnitary.Gate

/-! Compare coefficients after fixing all paired-letter outputs.
Each remaining slice is a matrix indexed by the two whole words.
Undoing their local gates isolates one input pair at a time. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordUnitary

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle Finset

variable {J A B C D : Type*} [Fintype J] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {R : A → A → J → C} {S : B → B → J → D}
  {f : A → A → UnitAddCircle} {g : B → B → UnitAddCircle}
  {U V : Gate A B} {M N : J → Gate C D}

/-- A coefficient before applying the two whole-word gates. -/
def input (R : A → A → J → C) (f : A → A → UnitAddCircle)
    (M N : J → Gate C D) (p q : J → D) : Matrix A A ℂ :=
  Matrix.of (fun x y => wave (f x y) * ∏ j, (M j).M (p j) (R x y j) * (N j).M (q j) (R x y j))

/-- A target coefficient. Both copies must match the recorded pair. -/
def output (S : B → B → J → D) (g : B → B → UnitAddCircle)
    (p q : J → D) : Matrix B B ℂ :=
  Matrix.of (fun z w => if S z w = p ∧ S z w = q then wave (g z w) else 0)

/-- Local unitary comparison of the two unnormalized coefficient arrays.
The two whole-word gates act on ket indices, hence the transpose on V. -/
def Maps (R : A → A → J → C) (S : B → B → J → D)
    (f : A → A → UnitAddCircle) (g : B → B → UnitAddCircle)
    (U V : Gate A B) (M N : J → Gate C D) : Prop :=
  ∀ p q, U.M * input R f M N p q * V.Mᵀ = output S g p q

theorem Maps.invert (h : Maps R S f g U V M N) (p q : J → D) :
    input R f M N p q = U.Mᴴ * output S g p q * V.Mᴴᵀ := by
  rw [← h,← Matrix.mul_assoc,← Matrix.mul_assoc,U.col,Matrix.one_mul,
    Matrix.mul_assoc,← Matrix.transpose_mul,V.col,Matrix.transpose_one,Matrix.mul_one]

theorem Maps.diagonal (h : Maps R S f g U V M N) (x y : A) (p q : J → D)
    (hp : ∀ j, (M j).M (p j) (R x y j) ≠ 0) (hq : ∀ j, (N j).M (q j) (R x y j) ≠ 0) :
    p = q := by
  by_contra hne
  have ho : output S g p q = 0 := by
    ext z w
    rw [output,Matrix.of_apply,ite_eq_right (fun hh => hne (hh.1.symm.trans hh.2))]
    rfl
  have hi := h.invert p q
  rw [ho,Matrix.mul_zero,Matrix.zero_mul] at hi
  have hz : input R f M N p q x y ≠ 0 := mul_ne_zero (wave_ne_zero _)
    (prod_ne_zero_iff.mpr fun j _ => mul_ne_zero (hp j) (hq j))
  exact hz (congrArg (fun m : Matrix A A ℂ => m x y) hi)

omit [Fintype J] in
/-- A gate may prescribe any one nonzero coordinate in a tuple of
outputs having nonzero product. -/
theorem select_entry (M : J → Gate C D) (v : J → C) (i : J) {b : D}
    (hb : (M i).M b (v i) ≠ 0) :
    ∃ p : J → D, p i = b ∧ ∀ j, (M j).M (p j) (v j) ≠ 0 := by
  choose p hp using fun j => (M j).support.forward (v j)
  refine ⟨Function.update p i b,Function.update_self ..,fun j => ?_⟩
  by_cases he : j = i
  · subst j
    rwa [Function.update_self]
  rw [Function.update_of_ne he]
  exact hp j

theorem Maps.paired (h : Maps R S f g U V M N) (hr : ∀ j c, ∃ x y, R x y j = c) :
    ∃ e : J → C ≃ D, ∀ j,
      (∀ a b, (M j).M b a ≠ 0 ↔ e j a = b) ∧
      (∀ a b, (N j).M b a ≠ 0 ↔ e j a = b) := by
  have hd (j : J) (a : C) (b c : D) (hb : (M j).M b a ≠ 0) (hc : (N j).M c a ≠ 0) :
      b = c := by
    obtain ⟨x,y,rfl⟩ := hr j a
    obtain ⟨p,hp,ht⟩ := select_entry M (R x y) j hb
    obtain ⟨q,hq,hs⟩ := select_entry N (R x y) j hc
    exact hp.symm.trans ((congrFun (h.diagonal x y p q ht hs) j).trans hq)
  choose e he using fun j => common_permutation (M j) (N j) (hd j)
  exact ⟨e,he⟩

end PhasePrices.RecordUnitary
