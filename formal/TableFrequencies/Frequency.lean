import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! Uniform frequencies in all moving intervals. The window starts at m
and has length L. Including zero only changes an initial term. -/

noncomputable section
namespace TableFrequencies

open Finset Classical

def indicator (p : Prop) : ℝ := if p then 1 else 0

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  unfold indicator
  split <;> norm_num

theorem indicator_le_one (p : Prop) : indicator p ≤ 1 := by
  unfold indicator
  split <;> norm_num

def hits (P : ℕ → Prop) (m L : ℕ) : ℝ :=
  ∑ t ∈ range L, indicator (P (m+t))

theorem hits_nonneg (P : ℕ → Prop) (m L : ℕ) : 0 ≤ hits P m L :=
  sum_nonneg fun _ _ => indicator_nonneg _

def UniformFrequency (P : ℕ → Prop) (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m L : ℕ, N ≤ L →
    |hits P m L - ρ*L| ≤ ε*L

theorem UniformFrequency.bounded_gaps {P : ℕ → Prop} {ρ : ℝ}
    (h : UniformFrequency P ρ) (hρ : 0 < ρ) :
    ∃ L : ℕ, ∀ m : ℕ, ∃ t < L, P (m+t) := by
  obtain ⟨N,hN⟩ := h (ρ/2) (half_pos hρ)
  refine ⟨N+1,?_⟩
  intro m
  by_contra hn
  have hz : hits P m (N+1) = 0 := by
    refine sum_eq_zero ?_
    intro t ht
    have he : ¬ P (m+t) := fun hp => hn ⟨t,mem_range.mp ht,hp⟩
    simp [indicator, he]
  have he := (abs_le.mp (hN m (N+1) (by omega))).1
  rw [hz] at he
  have hpos : 0 < ρ*((N+1 : ℕ) : ℝ) := mul_pos hρ (by positivity)
  linarith only [he,hpos]

variable {σ : Type*} {d : ℕ}

def wordAt (x : ℕ → σ) (word : Fin d → σ) (t : ℕ) : Prop :=
  ∀ i : Fin d, x (t+i.val) = word i

def disagree (x y : ℕ → σ) (t : ℕ) : Prop := x t ≠ y t

theorem word_change (x y : ℕ → σ) (word : Fin d → σ) (t : ℕ) :
    |indicator (wordAt x word t) - indicator (wordAt y word t)| ≤
      ∑ i : Fin d, indicator (disagree x y (t+i.val)) := by
  by_cases he : ∀ i : Fin d, x (t+i.val) = y (t+i.val)
  · have hw : wordAt x word t = wordAt y word t := by
      unfold wordAt
      simp only [he]
    rw [hw,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => indicator_nonneg _
  obtain ⟨i,hi⟩ := not_forall.mp he
  have hsum : indicator (disagree x y (t+i.val)) ≤
      ∑ j : Fin d, indicator (disagree x y (t+j.val)) :=
    single_le_sum (f := fun j : Fin d => indicator (disagree x y (t+j.val)))
      (fun _ _ => indicator_nonneg _) (mem_univ i)
  have hone : indicator (disagree x y (t+i.val)) = 1 := by
    simp [indicator,disagree,hi]
  rw [hone] at hsum
  refine le_trans ?_ hsum
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · exact (sub_le_self _ (indicator_nonneg _)).trans (indicator_le_one _)
  · exact (sub_le_self _ (indicator_nonneg _)).trans (indicator_le_one _)

theorem word_hits_change (x y : ℕ → σ) (word : Fin d → σ) (m L : ℕ) :
    |hits (wordAt x word) m L - hits (wordAt y word) m L| ≤
      ∑ i : Fin d, hits (disagree x y) (m+i.val) L := by
  unfold hits
  rw [← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  rw [sum_comm (s := (univ : Finset (Fin d)))]
  apply sum_le_sum
  intro t _
  simpa only [Nat.add_right_comm m t] using word_change x y word (m+t)

theorem word_frequency_transfer {x y : ℕ → σ} {word : Fin d → σ} {ρ : ℝ}
    (he : UniformFrequency (disagree x y) 0)
    (hy : UniformFrequency (wordAt y word) ρ) :
    UniformFrequency (wordAt x word) ρ := by
  intro ε hε
  let δ := ε/(d+1)
  have hd : 0 < (d : ℝ)+1 := by positivity
  have hδ : 0 < δ := div_pos hε hd
  obtain ⟨N,hN⟩ := he δ hδ
  obtain ⟨M,hM⟩ := hy δ hδ
  refine ⟨max N M,?_⟩
  intro m L hL
  have htop : (∑ i : Fin d, hits (disagree x y) (m+i.val) L) ≤ d*(δ*L) := by
    calc
      _ ≤ ∑ _i : Fin d, δ*L := by
        refine sum_le_sum ?_
        intro i _
        have hf := hN (m+i.val) L (le_trans (le_max_left _ _) hL)
        simpa only [zero_mul,sub_zero,abs_of_nonneg (hits_nonneg _ _ _)] using hf
      _ = _ := by simp
  calc
    _ ≤ |hits (wordAt x word) m L - hits (wordAt y word) m L| +
        |hits (wordAt y word) m L - ρ*L| := abs_sub_le _ _ _
    _ ≤ d*(δ*L)+δ*L :=
      add_le_add ((word_hits_change x y word m L).trans htop)
        (hM m L (le_trans (le_max_right _ _) hL))
    _ = ε*L := by
      unfold δ
      field_simp

end TableFrequencies
