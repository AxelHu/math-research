import MultiplicativeConvolutions.Renewal
import Mathlib.Tactic

/-! The reverse-renewal recursion counts the actual finite
prefixes compatible with a final delay. No lattice assumption is
made on the positive real letter durations. -/
noncomputable section
namespace ConditionalPowers.ReverseClockWords
open Finset
open MultiplicativeConvolutions

variable {A : Type*} [Fintype A]

def treeSum : ℕ→(List A→ℝ)→ℝ
  | 0,F => F []
  | n+1,F => F []+∑ a,treeSum n (fun w=>F (a::w))

theorem treeSum_congr (n : ℕ) (f g : List A→ℝ) (h : ∀ w,f w=g w) :
    treeSum n f=treeSum n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [treeSum,treeSum,h []]
    exact congrArg (fun x=>g []+x) (Finset.sum_congr rfl (fun a _=>ih _ _ (fun w=>h (a::w))))

theorem treeSum_mul_left (n : ℕ) (c : ℝ) (f : List A→ℝ) :
    treeSum n (fun w=>c*f w)=c*treeSum n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [treeSum,treeSum,mul_add,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl (fun a _=>ih _)

theorem treeSum_zero (n : ℕ) : treeSum (A:=A) n (fun _=>0)=0 := by
  have H := treeSum_mul_left (A:=A) n 0 (fun _=>0)
  simpa only [zero_mul] using H

omit [Fintype A] in
def duration (d : A→ℝ) (w : List A) : ℝ := (w.map d).sum

omit [Fintype A] in
def prior (p : A→ℝ) (w : List A) : ℝ := (w.map p).prod

omit [Fintype A] in
theorem duration_nonneg (d : A→ℝ) (hD : ∀ a,0≤d a) (w : List A) :
    0≤duration d w := by
  induction w with
  | nil => simp [duration]
  | cons a w ih =>
    change 0≤d a+duration d w
    exact add_nonneg (hD a) ih

def contribution (p d : A→ℝ) (t : ℝ) (w : List A) : ℝ :=
  if duration d w≤t then prior p w*survive p d (t-duration d w) else 0

theorem reversed_is_words (p d : A→ℝ) (hD : ∀ a,0≤d a)
    (n : ℕ) (t : ℝ) (ht : 0≤t) :
    reversed p d n t=treeSum n (contribution p d t) := by
  induction n generalizing t with
  | zero => simp [reversed,treeSum,contribution,duration,prior,ht]
  | succ n ih =>
    rw [reversed,treeSum]
    have hEmpty : contribution p d t []=survive p d t := by
      simp [contribution,duration,prior,ht]
    rw [hEmpty]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : d a≤t
    · rw [if_pos ha,ih (t-d a) (sub_nonneg.mpr ha),← treeSum_mul_left]
      apply treeSum_congr
      intro w
      unfold contribution
      change p a*(if duration d w≤t-d a then prior p w*survive p d (t-d a-duration d w) else 0)=
        (if d a+duration d w≤t then (p a*prior p w)*survive p d (t-(d a+duration d w)) else 0)
      have e : t-d a-duration d w=t-(d a+duration d w) := by ring
      rw [e]
      have e' : d a+duration d w≤t ↔ duration d w≤t-d a := by constructor <;> intro H <;> linarith
      simp only [e']
      split <;> simp only [mul_assoc,mul_zero]
    · rw [if_neg ha]
      have H (w : List A) : contribution p d t (a::w)=0 := by
        apply if_neg
        change ¬d a+duration d w≤t
        linarith only [lt_of_not_ge ha,duration_nonneg d hD w]
      rw [treeSum_congr _ _ _ H,treeSum_zero]

/-- A delay in an original start that can reach the given end state
via this reversed word is exactly end + time - consumed duration. -/
def fromDelay (d : A→ℝ) (u t : ℝ) (w : List A) : ℝ := u+t-duration d w

def incomingWord (p d : A→ℝ) (u t : ℝ) : List A→ℝ
  | [] => survive p d (u+t)
  | a::w => if u<d a ∧ d a+duration d w≤u+t then
      prior p (a::w) * survive p d (fromDelay d u t (a::w)) else 0

omit [Fintype A] in
theorem incoming_support_iff (d : A→ℝ) (u t : ℝ) (a : A) (w : List A) (hu : 0≤u) :
    (u<d a ∧ d a+duration d w≤u+t) ↔
      (0≤fromDelay d u t (a::w) ∧
        fromDelay d u t (a::w)+duration d w<t ∧
        t≤fromDelay d u t (a::w)+duration d (a::w)) := by
  unfold fromDelay
  change (u<d a ∧ d a+duration d w≤u+t) ↔
    (0≤u+t-(d a+duration d w) ∧ u+t-(d a+duration d w)+duration d w<t ∧
      t≤u+t-(d a+duration d w)+(d a+duration d w))
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨h₁,h₂,_⟩
    exact ⟨by linarith,by linarith⟩

theorem incoming_is_words (p d : A→ℝ) (hD : ∀ a,0≤d a) (n : ℕ) (u t : ℝ) :
    incoming p d n u t=treeSum (n+1) (incomingWord p d u t) := by
  rw [incoming,treeSum,incomingWord]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : u<d a ∧ d a≤u+t
  · rw [if_pos ha,reversed_is_words p d hD n (u+t-d a) (sub_nonneg.mpr ha.2),← treeSum_mul_left]
    apply treeSum_congr
    intro w
    rw [incomingWord]
    unfold contribution fromDelay
    change p a * (if duration d w≤u+t-d a then prior p w*survive p d (u+t-d a-duration d w) else 0)=
      (if u<d a ∧ d a+duration d w≤u+t then (p a*prior p w)*survive p d (u+t-(d a+duration d w)) else 0)
    have e : u+t-d a-duration d w=u+t-(d a+duration d w) := by ring
    have e' : (u<d a ∧ d a+duration d w≤u+t) ↔ duration d w≤u+t-d a := by
      simp only [ha.1,true_and]
      constructor <;> intro H <;> linarith
    rw [e]
    simp only [e']
    split <;> simp only [mul_assoc,mul_zero]
  · rw [if_neg ha]
    have H (w : List A) : incomingWord p d u t (a::w)=0 := by
      rw [incomingWord]
      refine if_neg (fun h=>ha ⟨h.1,?_⟩)
      linarith only [h.2,duration_nonneg d hD w]
    rw [treeSum_congr _ _ _ H,treeSum_zero]

theorem incoming_words_stationary (p d : A→ℝ) (hp : ∑ a,p a=1)
    {δ : ℝ} (hδ : 0≤δ) (hd : ∀ a,δ≤d a) (n : ℕ) (u t : ℝ)
    (ht : 0≤t) (hn : t<(n+1:ℝ)*δ) :
    treeSum (n+1) (incomingWord p d u t)=survive p d u := by
  rw [← incoming_is_words p d (fun a=>hδ.trans (hd a))]
  exact renewal_balance p d hp hd n u t ht hn

#print axioms reversed_is_words
#print axioms incoming_support_iff
#print axioms incoming_is_words
#print axioms incoming_words_stationary

end ConditionalPowers.ReverseClockWords
