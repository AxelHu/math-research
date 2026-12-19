import MultiplicativeConvolutions.List
import Mathlib.Data.Finset.Prod

/-! Identification of the paper's normalized list-decoding recurrence
with actual finite path probabilities and a lower bound on total
information. Null-probability transitions are handled explicitly. -/
noncomputable section
namespace MultiplicativeConvolutions.ActualListDecodingTree
open Set Finset
open MultiplicativeConvolutions
open scoped Classical

variable {S A B : Type*} [Fintype A]
  (wt : S→A→ℝ) (label : S→A→B) (step : S→A→S) (allowed : S→Finset B)

def words (A : Type*) [Fintype A] : ℕ→Finset (List A)
  | 0 => {[]}
  | n+1 => (Finset.univ ×ˢ words A n).image (fun p=>p.1::p.2)

def pathMass : S→List A→ℝ
  | _, [] => 1
  | s, a::v => wt s a*pathMass (step s a) v

def labelProduct : S→List A→ℝ
  | _, [] => 1
  | s, a::v => price wt label s (label s a)*labelProduct (step s a) v

def admitted : S→List A→Prop
  | _, [] => True
  | s, a::v => label s a∈allowed s ∧ admitted (step s a) v

theorem price_ge_atom (hw : ∀ s a,0≤wt s a) (s : S) (a : A) :
    wt s a≤price wt label s (label s a) := by
  classical
  have H := Finset.single_le_sum
    (f:=fun b : A=>if label s b=label s a then wt s b else 0)
    (fun b _=>by change 0≤(if label s b=label s a then wt s b else 0); split <;> simp [hw]) (Finset.mem_univ a)
  simpa only [if_true,price] using H

theorem sum_words_succ (n : ℕ) (g : List A→ℝ) :
    (∑ w∈words A (n+1),g w)=∑ a : A,∑ w∈words A n,g (a::w) := by
  rw [words,Finset.sum_image]
  · exact Finset.sum_product ..
  · intro x _ y _ H
    exact Prod.ext (List.cons.inj H).1 (List.cons.inj H).2

theorem retained_eq_actual_path_sum {J : ℝ}
    (hw : ∀ s a,0≤wt s a) (hJ : 0<J) (n : ℕ) (s : S) (q : ℝ) :
    retained wt label step allowed J n s q=
      ∑ w∈words A n,if admitted label step allowed s w ∧ J^n*labelProduct wt label step s w≤q
        then pathMass wt step s w else 0 := by
  classical
  induction n generalizing s q with
  | zero => simp [retained,words,admitted,labelProduct,pathMass]
  | succ n ih =>
    rw [sum_words_succ,retained]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hA : label s a∈allowed s
    · rw [if_pos hA,ih,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      by_cases hp : price wt label s (label s a)=0
      · have hz : wt s a=0 := le_antisymm (hp ▸ price_ge_atom wt label hw s a) (hw s a)
        simp [hz,pathMass]
      · have hP : 0<price wt label s (label s a) := lt_of_le_of_ne
          (price_nonneg wt label hw s (label s a)) (Ne.symm hp)
        have H : J^n*labelProduct wt label step (step s a) w≤q/(J*price wt label s (label s a)) ↔
            J^(n+1)*labelProduct wt label step s (a::w)≤q := by
          rw [le_div_iff₀ (mul_pos hJ hP)]
          have hE : (J^n*labelProduct wt label step (step s a) w)*(J*price wt label s (label s a)) =
              J^(n+1)*labelProduct wt label step s (a::w) := by
            rw [pow_succ,labelProduct]
            ring
          rw [hE]
        simp only [admitted,hA,true_and,pathMass,H,mul_ite,mul_zero]
    · simp [hA,admitted]

omit [Fintype A] in
theorem pathMass_nonneg (hw : ∀ s a,0≤wt s a) (s : S) (w : List A) :
    0≤pathMass wt step s w := by
  induction w generalizing s with
  | nil => exact zero_le_one
  | cons a w ih => exact mul_nonneg (hw s a) (ih (step s a))

theorem bounded_probability_for_actual_hit_paths {J : ℝ}
    (hw : ∀ s a,0≤wt s a) (hJ : 0<J) (hL : ∀ s,((allowed s).card:ℝ)≤J)
    (n : ℕ) (s : S) (q : ℝ) (hq : 0≤q) (hit : List A→Prop)
    (hh : ∀ w∈words A n,hit w→
      admitted label step allowed s w ∧ J^n*labelProduct wt label step s w≤q) :
    (∑ w∈words A n,if hit w then pathMass wt step s w else 0)≤q := by
  refine le_trans ?_ (retained_le wt label step allowed J hw hJ hL n s hq)
  rw [retained_eq_actual_path_sum wt label step allowed hw hJ]
  apply Finset.sum_le_sum
  intro w hW
  by_cases H : hit w
  · rw [if_pos H,if_pos (hh w hW H)]
  · rw [if_neg H]
    split
    · exact pathMass_nonneg wt step hw s w
    · exact le_rfl

end MultiplicativeConvolutions.ActualListDecodingTree
