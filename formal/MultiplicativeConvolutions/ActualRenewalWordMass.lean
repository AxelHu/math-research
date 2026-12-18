import MultiplicativeConvolutions.Renewal
import MultiplicativeConvolutions.ActualListDecodingTree
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! The finite renewal recurrence is a sum over actual words,
and records the next letter crossing the remaining time. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualRenewalWordMass
open Set Finset
open MultiplicativeConvolutions
open scoped Classical

variable {A : Type*} [Fintype A]

def boundedWords (A : Type*) [Fintype A] : ℕ→Finset (List A)
  | 0 => {[]}
  | n+1 => insert [] ((Finset.univ ×ˢ boundedWords A n).image (fun p=>p.1::p.2))

def duration (d : A→ℝ) (w : List A) : ℝ := (w.map d).sum
def wordWeight (p : A→ℝ) (w : List A) : ℝ := (w.map p).prod

theorem boundedWords_mem {k : ℕ} {w : List A} :
    w∈boundedWords A k ↔ w.length≤k := by
  induction k generalizing w with
  | zero => cases w <;> simp [boundedWords]
  | succ k ih =>
    cases w with
    | nil => simp [boundedWords]
    | cons a w =>
      rw [boundedWords,Finset.mem_insert]
      constructor
      · rintro (he | hh)
        · cases he
        · obtain ⟨⟨b,v⟩,hm,hv⟩ := Finset.mem_image.mp hh
          obtain ⟨rfl,rfl⟩ := List.cons.inj hv
          exact Nat.succ_le_succ (ih.mp (Finset.mem_product.mp hm).2)
      · intro h
        exact Or.inr (Finset.mem_image.mpr ⟨(a,w),
          Finset.mem_product.mpr ⟨Finset.mem_univ _,ih.mpr (Nat.le_of_succ_le_succ h)⟩,rfl⟩)

theorem sum_boundedWords_succ (n : ℕ) (f : List A→ℝ) :
    (∑ w∈boundedWords A (n+1),f w)=f []+∑ a : A,∑ w∈boundedWords A n,f (a::w) := by
  rw [boundedWords,Finset.sum_insert]
  · congr 1
    rw [Finset.sum_image]
    · exact Finset.sum_product ..
    · intro x _ y _ H
      exact Prod.ext (List.cons.inj H).1 (List.cons.inj H).2
  · simp

omit [Fintype A] in
theorem duration_nonneg (d : A→ℝ) (hd : ∀ a,0≤d a) (w : List A) : 0≤duration d w := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => exact add_nonneg (hd a) ih

theorem reversed_sum_actual_words (p d : A→ℝ) (hd : ∀ a,0≤d a) (n : ℕ) {t : ℝ} (ht : 0≤t) :
    reversed p d n t =
      ∑ w∈boundedWords A n,if duration d w≤t
        then wordWeight p w*survive p d (t-duration d w) else 0 := by
  induction n generalizing t with
  | zero => simp [reversed,boundedWords,duration,wordWeight,ht]
  | succ n ih =>
    rw [sum_boundedWords_succ,reversed]
    simp only [duration,wordWeight,List.map_nil,List.sum_nil,List.prod_nil,ht,if_true,sub_zero,one_mul,
      List.map_cons,List.sum_cons,List.prod_cons]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : d a≤t
    · rw [if_pos ha,ih (sub_nonneg.mpr ha),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      change p a*(if duration d v≤t-d a then _ else _) =
        if d a+duration d v≤t then _ else _
      have H : duration d v≤t-d a ↔ d a+duration d v≤t := by constructor <;> intro H <;> linarith
      by_cases hv : duration d v≤t-d a
      · rw [if_pos hv,if_pos (H.mp hv)]
        have He : t-(d a+duration d v)=t-d a-duration d v := by ring
        simp only [duration] at He
        rw [He]
        simp only [wordWeight,duration,mul_assoc]
      · rw [if_neg hv,if_neg (fun h=>hv (H.mpr h)),mul_zero]
    · rw [if_neg ha]
      symm
      apply Finset.sum_eq_zero
      intro v _
      change (if d a+duration d v≤t then _ else _) = 0
      rw [if_neg (by intro h; exact ha ((le_add_of_nonneg_right (duration_nonneg d hd v)).trans h))]

theorem incoming_sum_reversed_actual_words (p d : A→ℝ) (hd : ∀ a,0≤d a) (n : ℕ)
    {u t : ℝ} (hu : 0≤u) (ht : 0≤t) :
    incoming p d n u t =
      ∑ w∈boundedWords A (n+1),if (∀ a, w.head?=some a→u<d a) ∧ duration d w≤u+t
        then wordWeight p w*survive p d (u+t-duration d w) else 0 := by
  rw [sum_boundedWords_succ,incoming]
  simp only [List.head?_nil,reduceCtorEq,IsEmpty.forall_iff,implies_true,true_and,
    duration,wordWeight,List.map_nil,List.sum_nil,add_nonneg hu ht,if_true,List.prod_nil,one_mul,sub_zero,
    List.head?_cons,Option.some.injEq,forall_eq',List.map_cons,List.sum_cons,List.prod_cons]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : u<d a ∧ d a≤u+t
  · rw [if_pos ha,reversed_sum_actual_words p d hd n (sub_nonneg.mpr ha.2),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    have H : duration d v≤u+t-d a ↔ d a+duration d v≤u+t := by
      constructor <;> intro H <;> linarith
    change p a*(if duration d v≤u+t-d a then _ else _) =
        if u<d a ∧ d a+duration d v≤u+t then _ else _
    by_cases hv : duration d v≤u+t-d a
    · rw [if_pos hv,if_pos ⟨ha.1,H.mp hv⟩]
      have He : u+t-(d a+duration d v)=u+t-d a-duration d v := by ring
      simp only [duration] at He
      rw [He]
      simp only [wordWeight,duration,mul_assoc]
    · rw [if_neg hv,if_neg (fun h=>hv (H.mpr h.2)),mul_zero]
  · rw [if_neg ha]
    symm
    apply Finset.sum_eq_zero
    intro v _
    change (if u<d a ∧ d a+duration d v≤u+t then _ else _) = 0
    rw [if_neg (by intro h; exact ha ⟨h.1,(le_add_of_nonneg_right (duration_nonneg d hd v)).trans h.2⟩)]

end MultiplicativeConvolutions.ActualRenewalWordMass
