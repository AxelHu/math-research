module

public import PriceRecordSingle.Realize

/-! Full normalized one-readout arrays. Each readout and each record
has an independent complex unitary. No joint operation on the registers
is assumed in the definition of the comparison. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordUnitary PhasePrices.RecordArity Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

def ket (r : A → J → C) (f : A → UnitAddCircle) (x : A) (p : J → C) : ℂ :=
  scale A * target r f p x

theorem ket_norm [DecidableEq J] [Nonempty A] (r : A → J → C) (f : A → UnitAddCircle) :
    (∑ x, ∑ p, ‖ket r f x p‖ ^ 2) = 1 := by
  have h (x : A) : (∑ p, ‖ket r f x p‖ ^ 2) = (Fintype.card A : ℝ)⁻¹ := by
    rw [sum_eq_single_of_mem (r x) (mem_univ _)]
    · simp [ket,target,scale,wave,inv_pow,Real.sq_sqrt]
    intro p _ hp
    simp [ket,target,Ne.symm hp]
  simp only [h,sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)

variable [DecidableEq J]
  {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  {U : R → Gate A B} {M : J → Gate C D}

def Action (r : (R → A) → J → C) (s : (R → B) → J → D)
    (f : (R → A) → UnitAddCircle) (g : (R → B) → UnitAddCircle)
    (U : R → Gate A B) (M : J → Gate C D) : Prop :=
  ∀ (z : R → B) (p : J → D),
    (∑ x, ∑ a, ket r f x a *
      ((∏ i, (U i).M (z i) (x i)) * ∏ j, (M j).M (p j) (a j))) = ket s g z p

def Comparison (r : (R → A) → J → C) (s : (R → B) → J → D)
    (f : (R → A) → UnitAddCircle) (g : (R → B) → UnitAddCircle) : Prop :=
  ∃ (U : R → Gate A B) (M : J → Gate C D), Action r s f g U M

theorem ket_slice {T : Type*} [Fintype T]
    (r : T → J → C) (f : T → UnitAddCircle) (x : T) (d : ℂ)
    (M : J → Gate C D) (p : J → D) :
    (∑ a, ket r f x a * (d * ∏ j, (M j).M (p j) (a j))) =
      scale T * (d * source r f M p x) := by
  rw [sum_eq_single_of_mem (r x) (mem_univ _)]
  · simp only [ket,target,ite_true,source]
    ac_rfl
  intro a _ ha
  simp [ket,target,Ne.symm ha]

theorem expand (r : (R → A) → J → C) (f : (R → A) → UnitAddCircle)
    (U : R → Gate A B) (M : J → Gate C D) (z : R → B) (p : J → D) :
    (∑ x, ∑ a, ket r f x a *
      ((∏ i, (U i).M (z i) (x i)) * ∏ j, (M j).M (p j) (a j))) =
      scale (R → A) * ((tensor U).M.mulVec (source r f M p) z) := by
  simp only [ket_slice,← mul_sum]
  rfl

theorem action_iff [Nonempty A] :
    Action r s f g U M ↔ Grouped r s f g (tensor U) M := by
  have hc : scale (R → B) = scale (R → A) := by
    unfold scale
    rw [(tensor U).card_eq]
  constructor
  · intro h p
    funext z
    have hz := h z p
    rw [expand,ket,hc] at hz
    exact mul_left_cancel₀ (scale_ne_zero _) hz
  intro h z p
  rw [expand,ket,hc,h p]

/-- The individual witnesses recover the actual supports of all gates
if every source letter occurs. No independence assumption is needed. -/
theorem Action.recover [Nonempty A] (h : Action r s f g U M)
    (hs : Function.Injective s) (hd : Erasure s) (ho : ∀ j c, ∃ x, r x j = c) :
    ∃ (u : R → A ≃ B) (e : J → C ≃ D),
      (∀ i, Follows (U i) (u i)) ∧ (∀ j, Follows (M j) (e j)) ∧ Witnesses r s f g u e := by
  obtain ⟨u,e,hu,he,hw⟩ := (action_iff.mp h).recover hs hd
  exact ⟨u,e,hu,he.follows ho,hw⟩

/-- Full normalized comparison with arbitrary word phases and joint
readouts. Only the target code is required to correct one erasure. -/
theorem comparison_iff [Nonempty A] (hs : Function.Injective s) (hd : Erasure s) :
    Comparison r s f g ↔ ∃ (u : R → A ≃ B) (e : J → C ≃ D), Witnesses r s f g u e := by
  constructor
  · rintro ⟨U,M,h⟩
    obtain ⟨u,e,_,_,hw⟩ := (action_iff.mp h).recover hs hd
    exact ⟨u,e,hw⟩
  rintro ⟨u,e,h⟩
  obtain ⟨U,M,_,_,hm⟩ := realize h
  exact ⟨U,M,action_iff.mpr hm⟩

end PhasePrices.RecordSingle
