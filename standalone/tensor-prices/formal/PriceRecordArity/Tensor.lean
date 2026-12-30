module

public import PriceRecordUnitary.Normalized

/-! The tensor product of the independent whole-word unitaries. -/

@[expose] public section
noncomputable section
namespace PhasePrices.RecordArity

open scoped Classical Matrix
open PhasePrices.Parity PhasePrices.Rectangle PhasePrices.RecordUnitary Finset

variable {R J A B C D : Type*} [Fintype R] [DecidableEq R] [Fintype J]
  [Fintype A] [Fintype B] [Fintype C] [Fintype D]

omit [DecidableEq R] [Fintype A] in
theorem product_delta (x y : R → A) :
    (∏ i, if x i = y i then (1 : ℂ) else 0) = if x = y then 1 else 0 := by
  by_cases h : x = y
  · subst y
    simp
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem gate_row (U : Gate A B) (x y : B) :
    ∑ a, U.M x a * star (U.M y a) = if x = y then 1 else 0 := by
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply]
    using congrArg (fun M : Matrix B B ℂ => M x y) U.row

omit [Fintype A] in
theorem one_entry (a b : A) :
    (1 : Matrix A A ℂ) a b = if a = b then 1 else 0 := Matrix.one_apply

def tensor (U : R → Gate A B) : Gate (R → A) (R → B) where
  M := Matrix.of (fun z x => ∏ i, (U i).M (z i) (x i))
  col := by
    apply Matrix.ext
    intro x y
    rw [Matrix.mul_apply,one_entry]
    simp only [Matrix.conjTranspose_apply,Matrix.of_apply,star_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => star ((U i).M b (x i)) * (U i).M b (y i))]
    simp only [Gate.column,product_delta]
    congr 1
  row := by
    apply Matrix.ext
    intro z w
    rw [Matrix.mul_apply,one_entry]
    simp only [Matrix.conjTranspose_apply,Matrix.of_apply,star_prod,← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i a => (U i).M (z i) a * star ((U i).M (w i) a))]
    simp only [gate_row,product_delta]
    congr 1

theorem tensor_ne (U : R → Gate A B) (z : R → B) (x : R → A) :
    (tensor U).M z x ≠ 0 ↔ ∀ i, (U i).M (z i) (x i) ≠ 0 := by
  simp only [tensor,Matrix.of_apply,prod_ne_zero_iff,mem_univ,forall_const]

theorem tensor_permutation (U : R → Gate A B)
    (h : ∀ x z w, (tensor U).M z x ≠ 0 → (tensor U).M w x ≠ 0 → z = w) :
    ∃ u : R → A ≃ B, ∀ i, Follows (U i) (u i) := by
  have hi (i : R) (a : A) (b c : B) (hb : (U i).M b a ≠ 0) (hc : (U i).M c a ≠ 0) :
      b = c := by
    obtain ⟨z,hz,hs⟩ := select_entry U (fun _ => a) i hb
    obtain ⟨w,hw,ht⟩ := select_entry U (fun _ => a) i hc
    have he := h (fun _ => a) z w ((tensor_ne ..).mpr hs) ((tensor_ne ..).mpr ht)
    exact hz.symm.trans ((congrFun he i).trans hw)
  choose u hu using fun i => common_permutation (U i) (U i) (hi i)
  exact ⟨u,fun i => (hu i).1⟩

end PhasePrices.RecordArity
