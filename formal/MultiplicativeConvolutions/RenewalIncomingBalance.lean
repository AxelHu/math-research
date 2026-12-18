import MultiplicativeConvolutions.ActualRenewalWordMass
import MultiplicativeConvolutions.RenewalCutSemigroup

/-! Exact incoming renewal mass for true consumed words, in their
original chronological order, and the precise endpoint inequalities.
This is the pointwise calculation before integrating Haar measure. -/
noncomputable section
namespace MultiplicativeConvolutions.RenewalIncomingBalance
open Set Finset
open MultiplicativeConvolutions
open MultiplicativeConvolutions.ActualRenewalWordMass
open MultiplicativeConvolutions.FirstClockCut
open scoped Classical

variable {A : Type*} [Fintype A]

def enters (d : A→ℝ) (u t : ℝ) (w : List A) : Prop :=
  (∀ a,w.reverse.head?=some a→u<d a) ∧ duration d w≤u+t

omit [Fintype A] in
theorem duration_reverse (d : A→ℝ) (w : List A) : duration d w.reverse=duration d w := by
  rw [duration,List.map_reverse,List.sum_reverse]
  rfl

omit [Fintype A] in
theorem wordWeight_reverse (p : A→ℝ) (w : List A) : wordWeight p w.reverse=wordWeight p w := by
  rw [wordWeight,List.map_reverse,List.prod_reverse]
  rfl

theorem original_word_renewal_balance (p d : A→ℝ) (hp : ∑ a,p a=1)
    {ℓ : ℝ} (hℓ : 0<ℓ) (hd : ∀ a,ℓ≤d a) (n : ℕ) {u t : ℝ}
    (hu : 0≤u) (ht : 0≤t) (hN : t<(n+1:ℝ)*ℓ) :
    (∑ w∈boundedWords A (n+1),if enters d u t w
      then wordWeight p w*survive p d (u+t-duration d w) else 0)=survive p d u := by
  rw [←renewal_balance p d hp hd n u t ht hN,
    incoming_sum_reversed_actual_words p d (fun a=>hℓ.le.trans (hd a)) n hu ht]
  have hRev {w : List A} (hw : w∈boundedWords A (n+1)) : w.reverse∈boundedWords A (n+1) := by
    rw [boundedWords_mem,List.length_reverse]
    exact boundedWords_mem.mp hw
  apply Finset.sum_bij (fun w _=>w.reverse)
    (fun _ hw=>hRev hw)
    (fun w _ v _ h=>by simpa using congrArg List.reverse h)
    (fun w hw=>⟨w.reverse,hRev hw,by simp⟩)
  intro w _
  simp only [enters,wordWeight_reverse,duration_reverse]
  by_cases h : (∀ a,w.reverse.head?=some a→u<d a) ∧ duration d w≤u+t
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

omit [Fintype A] in
theorem cut_eq_succ_iff (d : A→ℝ) {a : ℝ} (ha : 0<a) (hA : ∀ j,a≤d j)
    (x : ℕ→A) (t : ℝ) (k : ℕ) :
    firstCut d ha hA x t=k+1 ↔ t≤elapsed d x (k+1) ∧ elapsed d x k<t := by
  constructor
  · intro h
    refine ⟨?_,firstCut_earlier d ha hA x t (by omega)⟩
    exact h ▸ firstCut_reaches d ha hA x t
  · rintro ⟨hF,hP⟩
    refine le_antisymm (Nat.find_min' (exists_cut d ha hA x t) hF) (Nat.succ_le_of_lt ?_)
    by_contra! H
    have hm := elapsed_mono d x (fun a=>(ha.trans_le (hA a)).le)
    exact (not_lt_of_ge ((firstCut_reaches d ha hA x t).trans (hm H))) hP

omit [Fintype A] in
theorem translate_incoming_cut_guard (d : A→ℝ) {a : ℝ} (ha : 0<a)
    (hA : ∀ j,a≤d j) (x : ℕ→A) (u t : ℝ) (hu : 0≤u) (k : ℕ) :
    let c := u+t-elapsed d x (k+1)
    (0≤c ∧ firstCut d ha hA x (t-c)=k+1) ↔
      u<d (x k) ∧ elapsed d x (k+1)≤u+t := by
  dsimp only
  rw [cut_eq_succ_iff,elapsed_succ]
  constructor
  · intro h
    exact ⟨by linarith [h.2.2],by linarith [h.1]⟩
  · intro h
    refine ⟨?_,?_,?_⟩ <;> linarith [h.1,h.2]

end MultiplicativeConvolutions.RenewalIncomingBalance
