import MultiplicativeConvolutions.ActualListDecodingTree
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The logarithmic information threshold used in the paper matches
the finite actual-list mass test, including all zero-weight paths. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarListInformation
open Set Finset
open MultiplicativeConvolutions
open MultiplicativeConvolutions.ActualListDecodingTree
open scoped Classical

variable {S A B : Type*} [Fintype A]
  (wt : S→A→ℝ) (label : S→A→B) (step : S→A→S) (allowed : S→Finset B)

def information : S→List A→ℝ
  | _, [] => 0
  | s, a::w => -Real.log (price wt label s (label s a))+information (step s a) w

theorem words_length {n : ℕ} {w : List A} (hw : w∈words A n) : w.length=n := by
  induction n generalizing w with
  | zero => simpa [words] using hw
  | succ n ih =>
    rw [words,Finset.mem_image] at hw
    obtain ⟨⟨a,v⟩,hm,rfl⟩ := hw
    rw [Finset.mem_product] at hm
    simp only [List.length_cons,ih hm.2]

theorem labelProduct_pos_of_pathMass (hw : ∀ s a,0≤wt s a) {s : S} {w : List A}
    (hp : 0<pathMass wt step s w) : 0<labelProduct wt label step s w := by
  induction w generalizing s with
  | nil => norm_num [labelProduct]
  | cons a w ih =>
    change 0<wt s a*pathMass wt step (step s a) w at hp
    have hpa : 0<wt s a := (pos_of_mul_pos_left hp (pathMass_nonneg wt step hw _ _))
    have hpw : 0<pathMass wt step (step s a) w := pos_of_mul_pos_right hp (hw s a)
    exact mul_pos (hpa.trans_le (price_ge_atom wt label hw s a)) (ih hpw)

theorem log_labelProduct_of_pathMass (hw : ∀ s a,0≤wt s a) {s : S} {w : List A}
    (hp : 0<pathMass wt step s w) :
    Real.log (labelProduct wt label step s w) = -information wt label step s w := by
  induction w generalizing s with
  | nil => simp [labelProduct,information]
  | cons a w ih =>
    change 0<wt s a*pathMass wt step (step s a) w at hp
    have hpa : 0<wt s a := pos_of_mul_pos_left hp (pathMass_nonneg wt step hw _ _)
    have hpw : 0<pathMass wt step (step s a) w := pos_of_mul_pos_right hp (hw s a)
    rw [labelProduct,information,Real.log_mul (hpa.trans_le (price_ge_atom wt label hw s a)).ne'
      (labelProduct_pos_of_pathMass wt label step hw hpw).ne',ih hpw]
    ring

theorem list_information_ball_mass {J u : ℝ} (hJ : 0<J)
    (hw : ∀ s a,0≤wt s a) (hL : ∀ s,((allowed s).card:ℝ)≤J)
    (n : ℕ) (s : S) (hit : List A→Prop)
    (ha : ∀ w∈words A n,hit w→admitted label step allowed s w) :
    (∑ w∈words A n,if hit w ∧ u ≤ information wt label step s w-(n:ℝ)*Real.log J
      then pathMass wt step s w else 0)≤Real.exp (-u) := by
  let hit' (w : List A) := hit w ∧ u ≤ information wt label step s w-(n:ℝ)*Real.log J ∧
    0<pathMass wt step s w
  have hp := bounded_probability_for_actual_hit_paths wt label step allowed hw hJ hL n s
    (Real.exp (-u)) (Real.exp_pos _).le hit' (fun w hW h=>by
      refine ⟨ha w hW h.1,?_⟩
      have hP := labelProduct_pos_of_pathMass wt label step hw h.2.2
      have hl := log_labelProduct_of_pathMass wt label step hw h.2.2
      apply (Real.log_le_log_iff (mul_pos (pow_pos hJ _) hP) (Real.exp_pos _)).mp
      rw [Real.log_mul (pow_ne_zero _ hJ.ne') hP.ne',Real.log_pow,hl,Real.log_exp]
      linarith only [h.2.1])
  refine le_trans (le_of_eq ?_) hp
  apply Finset.sum_congr rfl
  intro w _
  by_cases H : 0<pathMass wt step s w
  · simp [hit',H]
  · have h0 : pathMass wt step s w=0 :=
      le_antisymm (le_of_not_gt H) (pathMass_nonneg wt step hw s w)
    simp [hit',h0]

end MultiplicativeConvolutions.CalendarListInformation
