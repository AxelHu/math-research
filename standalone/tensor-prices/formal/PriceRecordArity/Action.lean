module

public import PriceRecordArity.Witness

/-! Full normalized coefficients at any finite number of records.
For |R| words from A the normalization is 1/sqrt(|A|^|R|). -/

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

def scale (A : Type*) [Fintype A] : ℂ :=
  (↑(Real.sqrt (Fintype.card A)) : ℂ)⁻¹

theorem scale_ne_zero (A : Type*) [Fintype A] [Nonempty A] : scale A ≠ 0 := by
  unfold scale
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')

def ket (r : A → J → C) (f : A → UnitAddCircle)
    (x : A) (p q : J → C) : ℂ := scale A * target r f p q x

theorem ket_norm [DecidableEq J] [Nonempty A] (r : A → J → C) (f : A → UnitAddCircle) :
    (∑ x, ∑ p, ∑ q, ‖ket r f x p q‖ ^ 2) = 1 := by
  have h (x : A) : (∑ p, ∑ q, ‖ket r f x p q‖ ^ 2) = (Fintype.card A : ℝ)⁻¹ := by
    rw [sum_eq_single_of_mem (r x) (mem_univ _),
      sum_eq_single_of_mem (r x) (mem_univ _)]
    · simp [ket,target,scale,wave,inv_pow,Real.sq_sqrt]
    · intro q _ hq
      simp [ket,target,Ne.symm hq]
    · intro p _ hp
      simp [ket,target,Ne.symm hp]
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

/-- The whole-word matrices and the two gates at every readout act
independently. All ket indices are included in the summation. -/
def Action [DecidableEq J] (r : (R → A) → J → C) (s : (R → B) → J → D)
    (f : (R → A) → UnitAddCircle) (g : (R → B) → UnitAddCircle)
    (U : R → Gate A B) (M N : J → Gate C D) : Prop :=
  ∀ (z : R → B) (p q : J → D),
    (∑ x, ∑ a, ∑ b, ket r f x a b *
      ((∏ i, (U i).M (z i) (x i)) * ∏ j, (M j).M (p j) (a j) * (N j).M (q j) (b j))) =
      ket s g z p q

theorem ket_slice [DecidableEq J] {T : Type*} [Fintype T]
    (r : T → J → C) (f : T → UnitAddCircle) (x : T) (d : ℂ)
    (M N : J → Gate C D) (p q : J → D) :
    (∑ a, ∑ b, ket r f x a b * (d * ∏ j, (M j).M (p j) (a j) * (N j).M (q j) (b j))) =
      scale T * (d * source r f M N p q x) := by
  rw [sum_eq_single_of_mem (r x) (mem_univ _),
    sum_eq_single_of_mem (r x) (mem_univ _)]
  · simp only [ket,target,and_self,ite_true,source]
    ac_rfl
  · intro b _ hb
    simp [ket,target,Ne.symm hb]
  · intro a _ ha
    simp [ket,target,Ne.symm ha]

theorem action_iff [DecidableEq J] [Nonempty A] :
    Action r s f g U M N ↔ Grouped r s f g (tensor U) M N := by
  have hc : scale (R → B) = scale (R → A) := by
    unfold scale
    rw [(tensor U).card_eq]
  have he (z : R → B) (p q : J → D) :
      (∑ x, ∑ a, ∑ b, ket r f x a b *
        ((∏ i, (U i).M (z i) (x i)) * ∏ j, (M j).M (p j) (a j) * (N j).M (q j) (b j))) =
        scale (R → A) * ((tensor U).M.mulVec (source r f M N p q) z) := by
    simp only [ket_slice,← mul_sum]
    rfl
  constructor
  · intro h p q
    funext z
    have hz := h z p q
    rw [he,ket,hc] at hz
    exact mul_left_cancel₀ (scale_ne_zero _) hz
  · intro h z p q
    rw [he,ket,hc,h p q]

end PhasePrices.RecordArity
