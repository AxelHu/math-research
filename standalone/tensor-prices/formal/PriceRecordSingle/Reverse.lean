module

public import PriceRecordSingle.Multiplicity

/-! Reversing all gates exchanges the two normalized coefficient
arrays. Consequently one-erasure recovery on either side suffices
for the monomial criterion. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordSingle

open scoped Classical Matrix
open PhasePrices.RecordUnitary PhasePrices.RecordArity Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  {r : (R → A) → J → C} {s : (R → B) → J → D}
  {f : (R → A) → UnitAddCircle} {g : (R → B) → UnitAddCircle}
  {U : R → Gate A B} {M : J → Gate C D}

def adjoint (U : Gate A B) : Gate B A where
  M := U.Mᴴ
  col := by rw [Matrix.conjTranspose_conjTranspose,U.row]
  row := by rw [Matrix.conjTranspose_conjTranspose,U.col]

theorem tensor_adjoint (U : R → Gate A B) :
    (tensor (fun i => adjoint (U i))).M = (tensor U).Mᴴ := by
  apply Matrix.ext
  intro x y
  simp only [tensor,Matrix.of_apply,adjoint,Matrix.conjTranspose_apply,star_prod]

def array (r : A → J → C) (f : A → UnitAddCircle) : Matrix A (J → C) ℂ :=
  Matrix.of (ket r f)

theorem array_iff :
    Action r s f g U M ↔
      (tensor U).M * (array r f * (tensor M).Mᵀ) = array s g := by
  rw [← Matrix.ext_iff]
  unfold Action
  simp only [Matrix.mul_apply,Matrix.transpose_apply,array,Matrix.of_apply,tensor,mul_sum]
  simp only [mul_left_comm (_ : ℂ) (ket r f _ _)]

private theorem undo_array (X : Matrix A C ℂ) (V : Gate A B) (W : Gate C D) :
    V.Mᴴ * ((V.M * (X * W.Mᵀ)) * W.Mᴴᵀ) = X := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.transpose_mul,
    W.col,Matrix.transpose_one,Matrix.mul_one,← Matrix.mul_assoc,V.col,Matrix.one_mul]

theorem Action.reverse (h : Action r s f g U M) :
    Action s r g f (fun i => adjoint (U i)) (fun j => adjoint (M j)) := by
  rw [array_iff,tensor_adjoint,tensor_adjoint,← array_iff.mp h]
  exact undo_array _ _ _

theorem Comparison.reverse (h : Comparison r s f g) : Comparison s r g f := by
  obtain ⟨U,M,hh⟩ := h
  exact ⟨_,_,hh.reverse⟩

omit [DecidableEq R] [DecidableEq J] [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem reverse_witnesses {u : R → A ≃ B} {e : J → C ≃ D} (h : Witnesses r s f g u e) :
    Witnesses s r g f (fun i => (u i).symm) (fun j => (e j).symm) := by
  obtain ⟨a,t,he,ht⟩ := h
  let x (y : R → B) (i : R) := (u i).symm (y i)
  have hx (y : R → B) : (fun i => u i (x y i)) = y :=
    funext fun i => (u i).apply_symm_apply _
  have hr (y : R → B) (j : J) : (e j).symm (s y j) = r (x y) j := by
    apply (e j).injective
    rw [Equiv.apply_symm_apply,he,hx]
  refine ⟨fun i b => -a i ((u i).symm b),fun j d => -t j ((e j).symm d),hr,?_⟩
  intro y
  have hv := ht (x y)
  rw [hx] at hv
  simp only [hr,sum_neg_distrib,← neg_add]
  exact (neg_sub (f (x y)) (g y)).symm.trans (congrArg Neg.neg hv)

theorem comparison_iff_left [Nonempty A] [Nonempty B]
    (hr : Function.Injective r) (hd : Erasure r) :
    Comparison r s f g ↔ ∃ (u : R → A ≃ B) (e : J → C ≃ D), Witnesses r s f g u e := by
  constructor
  · intro h
    obtain ⟨u,e,hw⟩ := (comparison_iff hr hd).mp h.reverse
    exact ⟨_,_,reverse_witnesses hw⟩
  rintro ⟨u,e,h⟩
  obtain ⟨U,M,_,_,hg⟩ := realize h
  exact ⟨U,M,action_iff.mpr hg⟩

end PhasePrices.RecordSingle
