import ConditionalPowers.JointClockSemigroup
import Mathlib.Tactic

/-! Membership in the closed clock group does not depend on all
arms reading the same number of letters. -/
noncomputable section
namespace ConditionalPowers.ClockWordGroup
open Set JointClockSemigroup
variable {I : Type*} [Fintype I] [DecidableEq I] {A G : I→Type*}
variable [∀ i,Group (G i)]

theorem optional_tuple_mem (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i) (a : ∀ i,Option (A i)) :
    element d U 0 (fun i=>(a i).toList)∈Subgroup.closure (generators d U) := by
  let F (l : Finset I) (i : I) : List (A i) := if i∈l then (a i).toList else []
  have H (l : Finset I) : element d U 0 (F l)∈Subgroup.closure (generators d U) := by
    induction l using Finset.induction_on with
    | empty =>
      have e : F ∅=fun _=>[] := by funext k; simp [F]
      rw [e,element_zero_empty]
      exact Subgroup.one_mem _
    | @insert j l hj ih =>
      cases h : a j with
      | none =>
        have E : F (insert j l)=F l := by
          funext i
          by_cases hi : i=j
          · subst i
            simp [F,h,hj]
          · simp [F,hi]
        rwa [E]
      | some b =>
        have gen : element d U 0 (single j b)∈Subgroup.closure (generators d U) :=
          Subgroup.subset_closure (Or.inr ⟨⟨j,b⟩,rfl⟩)
        have hM := Subgroup.mul_mem _ ih gen
        rw [element_mul,zero_add] at hM
        have E : (fun i=>F l i++single j b i)=F (insert j l) := by
          funext i
          by_cases hi : i=j
          · subst i
            simp [F,hj,h,single_self]
          · simp [F,hi,single_other b (Ne.symm hi)]
        rw [E] at hM
        exact hM
  have E : F Finset.univ=fun i=>(a i).toList := by funext i; simp [F]
  simpa only [E] using H Finset.univ

theorem dropLast_append_option (α : Type*) (w : List α) :
    w.dropLast++w.getLast?.toList=w := by
  cases h : w.getLast? with
  | none =>
    have he : w=[] := List.getLast?_eq_none_iff.mp h
    subst w
    rfl
  | some b =>
    rw [Option.toList_some]
    exact List.dropLast_append_getLast? b (by simp only [h,Option.mem_def])

theorem tuple_word_mem (d : ∀ i,A i→ℝ) (U : ∀ i,A i→G i)
    (t : ℝ) (w : ∀ i,List (A i)) :
    element d U t w∈Subgroup.closure (generators d U) := by
  have h0 : ∀ n : ℕ,∀ v : ∀ i,List (A i), (∀ i,(v i).length≤n) →
      element d U 0 v∈Subgroup.closure (generators d U) := by
    intro n
    induction n with
    | zero =>
      intro v hv
      have E : v=fun _=>[] := by
        funext i
        exact List.length_eq_zero_iff.mp (Nat.le_zero.mp (hv i))
      rw [E,element_zero_empty]
      exact Subgroup.one_mem _
    | succ n ih =>
      intro v hv
      have hP := ih (fun i=>(v i).dropLast) (fun i=>by
        rw [List.length_dropLast]
        have H := hv i
        omega)
      have hL := optional_tuple_mem d U (fun i=>(v i).getLast?)
      have h := Subgroup.mul_mem _ hP hL
      rw [element_mul,zero_add] at h
      simpa only [dropLast_append_option] using h
  have hw := h0 (∑ i,(w i).length) w (fun i=>
    Finset.single_le_sum (f:=fun j=>(w j).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i))
  have hs : commonShift (G:=G) t∈Subgroup.closure (generators d U) :=
    Subgroup.subset_closure (Or.inl ⟨t,rfl⟩)
  have H := Subgroup.mul_mem _ hs hw
  rw [←element_empty_eq_shift d U,element_mul,add_zero] at H
  simpa only [List.nil_append] using H

#print axioms optional_tuple_mem
#print axioms tuple_word_mem
end ConditionalPowers.ClockWordGroup
