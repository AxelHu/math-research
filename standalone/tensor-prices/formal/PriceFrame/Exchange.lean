module
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Two disjoint information sets after puncturing

A linear code on the coordinates I is a subspace of functions over
a field. A coordinate set is free if arbitrary prescriptions there
extend to a codeword. We first establish the one-coordinate exchange
needed for the puncturing argument.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

variable {F I : Type*} [Field F] [DecidableEq I]
    {R : Submodule F (I → F)} {A B : Finset I}

/-- Arbitrary values can be prescribed on A. -/
def Free (R : Submodule F (I → F)) (A : Finset I) : Prop :=
  ∀ t : I → F, ∃ x ∈ R, ∀ i ∈ A, x i = t i

/-- Restriction to A detects all words of the code. -/
def Detects (R : Submodule F (I → F)) (A : Finset I) : Prop :=
  ∀ x ∈ R, (∀ i ∈ A, x i = 0) → x = 0

omit [DecidableEq I] in
theorem free_empty (R : Submodule F (I → F)) : Free R ∅ :=
  fun _ => ⟨0, R.zero_mem, fun _ hi => False.elim (notMem_empty _ hi)⟩

omit [DecidableEq I] in
theorem Free.mono (h : Free R A) (hb : B ⊆ A) : Free R B := by
  intro t
  obtain ⟨x,hx,he⟩ := h t
  exact ⟨x,hx,fun i hi => he i (hb hi)⟩

theorem Free.card_le [Fintype I] (h : Free R A) : A.card ≤ finrank F R := by
  let p := (LinearMap.funLeft F F (fun i : A => i.val)).comp R.subtype
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨v,hv,he⟩ := h (fun i => if hi : i ∈ A then x ⟨i,hi⟩ else 0)
    exact ⟨⟨v,hv⟩, funext fun i => (he i i.property).trans (dite_eq_left i.property)⟩
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_surjective hs

omit [DecidableEq I] in
theorem Detects.le_card [Fintype I] (h : Detects R A) : finrank F R ≤ A.card := by
  let p := (LinearMap.funLeft F F (fun i : A => i.val)).comp R.subtype
  have hs : Function.Injective p := by
    intro x y he
    exact Subtype.ext (sub_eq_zero.mp (h (x.val - y.val) (R.sub_mem x.property y.property)
      fun i hi => sub_eq_zero.mpr (congrFun he ⟨i,hi⟩)))
  simpa only [finrank_pi, Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hs

theorem Free.extend (h : Free R A) {j : I} {x : I → F} (hx : x ∈ R)
    (hz : ∀ i ∈ A, x i = 0) (hn : x j ≠ 0) :
    Free R (insert j A) := by
  intro t
  obtain ⟨y, hy, he⟩ := h t
  refine ⟨y + ((t j - y j) / x j) • x, R.add_mem hy (R.smul_mem _ hx), ?_⟩
  intro i hi
  rcases mem_insert.mp hi with rfl | hi
  · simp [div_mul_cancel₀ _ hn]
  · simp [hz i hi, he i hi]

/-- If a word is nonzero at an unused coordinate, add that coordinate
or exchange out a coordinate at which the same word is nonzero. -/
theorem Free.exchange (h : Free R A) {j : I} {v : I → F} (hv : v ∈ R)
    (hn : v j ≠ 0) :
    Free R (insert j A) ∨ ∃ i ∈ A, v i ≠ 0 ∧ Free R (insert j (A.erase i)) := by
  classical
  by_cases he : ∃ x ∈ R, (∀ i ∈ A, x i = 0) ∧ x j ≠ 0
  · obtain ⟨x,hx,hz,hj⟩ := he
    exact Or.inl (h.extend hx hz hj)
  right
  have ht (i : I) : ∃ x ∈ R, ∀ k ∈ A, x k = if k = i then 1 else 0 := h _
  choose x hx hxA using ht
  let y := ∑ i ∈ A, v i • x i
  have hy : y ∈ R := R.sum_mem fun i _ => R.smul_mem _ (hx i)
  have hz (k : I) (hk : k ∈ A) : (v - y) k = 0 := by
    rw [Pi.sub_apply, show y k = v k from ?_, sub_self]
    unfold y
    rw [Finset.sum_apply, sum_eq_single_of_mem k hk]
    · simp [hxA k k hk]
    · intro i _ hi
      simp [hxA i k hk, hi.symm]
  have hxy : y j ≠ 0 := fun hh => he ⟨v - y,R.sub_mem hv hy,hz,by simpa [hh] using hn⟩
  unfold y at hxy
  rw [Finset.sum_apply] at hxy
  obtain ⟨i,hi,hne⟩ := exists_ne_zero_of_sum_ne_zero hxy
  simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at hne
  refine ⟨i,hi,hne.1,(h.mono (erase_subset i A)).extend (hx i) ?_ hne.2⟩
  intro k hk
  exact (hxA i k (mem_erase.mp hk).2).trans (ite_eq_right (mem_erase.mp hk).1)

end
end PhasePrices.Frame
