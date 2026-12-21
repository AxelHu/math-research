import SliceWindows.Segments

/-!
# A finite bound for failures of the spatial test

The intervals used to pay for failures are constructed during the proof.
No hypothesis on the number, overlap or measurability of the witnesses
is needed.
-/

open Finset
open scoped Classical

noncomputable section

namespace SliceWindows

def Good (u : ℕ → ℝ) (t ε : ℝ) (i l : ℕ) : Prop :=
  ∀ v : ℕ, 1 ≤ v → v ≤ l → (t-ε)*v - ε*l ≤ segment u i v

def bad (u : ℕ → ℝ) (t ε : ℝ) (l i : ℕ) : ℝ :=
  if Good u t ε i l then 0 else 1

/-- At the leftmost unpaid start, either advance by one or choose a
witness interval that pays for every marked position it contains. -/
theorem greedy_charge {z mark : ℕ → ℝ} {c : ℝ} (hz : ∀ i, 0 ≤ z i)
    (hm : ∀ i, mark i ≤ 1) (hc : 0 ≤ c) (i N : ℕ)
    (pay : ∀ j, i ≤ j → j < i+N → mark j ≠ 0 →
      ∃ v : ℕ, 1 ≤ v ∧ j+v ≤ i+N ∧ c*v ≤ segment z j v) :
    c * segment mark i N ≤ segment z i N := by
  induction N using Nat.strong_induction_on generalizing i with
  | h N ih =>
    by_cases hN : N = 0
    · simp [hN, segment]
    have first : ∃ v : ℕ, 1 ≤ v ∧ v ≤ N ∧ c * segment mark i v ≤ segment z i v := by
      by_cases hi : mark i = 0
      · exact ⟨1, le_rfl, by omega, by simpa [segment, hi] using hz i⟩
      obtain ⟨v,hv,hv',hp⟩ := pay i le_rfl (by omega) hi
      have hv1 : segment mark i v ≤ v := by
        simpa using (sum_le_sum (s := range v) (f := fun k => mark (i+k))
          (g := fun _ => (1:ℝ)) fun k _ => hm (i+k))
      exact ⟨v,hv,by omega,(mul_le_mul_of_nonneg_left hv1 hc).trans hp⟩
    obtain ⟨v,hv,hv',hp⟩ := first
    have rest := ih (N-v) (by omega) (i+v) (by
      intro j hj hj' hmark
      obtain ⟨w,hw,hw',hcost⟩ := pay j (by omega) (by omega) hmark
      exact ⟨w,hw,by omega,hcost⟩)
    have h := add_le_add hp rest
    rw [← mul_add, ← segment_add, ← segment_add, Nat.add_sub_of_le hv'] at h
    exact h

/-- Each increment contributes to at most b of the short windows. -/
theorem sliding_sum_le {u : ℕ → ℝ} (hu : ∀ j, 0 ≤ u j) (i v b : ℕ) :
    ∑ r ∈ range (v+1-b), segment u (i+r) b ≤ b * segment u i v := by
  unfold segment
  rw [sum_comm]
  calc
    _ ≤ ∑ _k ∈ range b, ∑ r ∈ range v, u (i+r) := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      have hsub : (range (v+1-b)).image (fun r => r+k) ⊆ range v := by
        intro j hj
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hj
        have := mem_range.mp hr
        exact mem_range.mpr (by omega)
      have hi : Set.InjOn (fun r : ℕ => r+k) ↑(range (v+1-b)) :=
        fun _ _ _ _ e => Nat.add_right_cancel e
      have h := sum_le_sum_of_subset_of_nonneg (f := fun r => u (i+r))
        hsub (fun _ _ _ => hu _)
      rw [sum_image hi] at h
      simpa only [Nat.add_assoc] using h
    _ = _ := by simp

/-- A violating prefix of length v pays even after keeping only the
v+1-b starts of complete subwindows. -/
theorem witness_charge {u : ℕ → ℝ} {t ε : ℝ} (hu : ∀ j, 0 ≤ u j)
    (ht : 0 ≤ t) (he : 0 < ε) {l b i : ℕ} (hb : 1 ≤ b)
    (hl : t*b ≤ ε*l) (hbad : ¬ Good u t ε i l) :
    ∃ w : ℕ, 1 ≤ w ∧ w+b ≤ l+1 ∧
      ε*b*w ≤ segment (fun j => |segment u j b - t*b|) i w := by
  unfold Good at hbad
  push Not at hbad
  obtain ⟨v,hv,hvl,hv'⟩ := hbad
  have htv : t*b < t*v := by
    have hp : 0 ≤ ε*v := by positivity
    linarith [segment_nonneg hu i v]
  have hvb : b ≤ v := by
    by_contra! hvb
    exact (not_le_of_gt htv) (mul_le_mul_of_nonneg_left (by exact_mod_cast hvb.le) ht)
  let w := v+1-b
  have hw : (w:ℝ) ≤ v := by exact_mod_cast (show w ≤ v by dsimp [w]; omega)
  have heq : (w:ℝ) + b = v + 1 := by
    exact_mod_cast (show w+b = v+1 by dsimp [w]; omega)
  have hdef : ε*w ≤ t*w - segment u i v := by
    have h1 := mul_le_mul_of_nonneg_left hw he.le
    have h2 := congrArg (fun y : ℝ => t*y) heq
    dsimp at h2
    linarith
  refine ⟨w,by dsimp [w]; omega,by dsimp [w]; omega,?_⟩
  have hsum : ∑ r ∈ range w, (t*b - segment u (i+r) b) ≤
      segment (fun j => |segment u j b - t*b|) i w := by
    refine sum_le_sum fun r _ => ?_
    simpa only [neg_sub] using neg_le_abs (segment u (i+r) b - t*b)
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  have hslide : ∑ r ∈ range w, segment u (i+r) b ≤ b * segment u i v :=
    sliding_sum_le hu i v b
  linarith [mul_le_mul_of_nonneg_left hdef (show (0:ℝ) ≤ b by positivity)]

/-- This is the bad-start count in Section 5.2.  It suffices to take
t b ≤ ε l in place of the more generous cutoff in the paper. -/
theorem bad_starts_le {u : ℕ → ℝ} {t ε : ℝ} (hu : ∀ j, 0 ≤ u j)
    (ht : 0 ≤ t) (he : 0 < ε) {l b n : ℕ} (hb : 1 ≤ b) (hbl : b ≤ l)
    (hl : t*b ≤ ε*l) :
    ε*b * (∑ i ∈ starts n l, bad u t ε l i) ≤ absCost u t n b := by
  let mark (i : ℕ) := if i+l ≤ n then bad u t ε l i else 0
  let z (i : ℕ) := |segment u i b - t*b|
  have hn (i) : 0 ≤ mark i := by
    unfold mark bad
    split_ifs <;> norm_num
  have hm (i) : mark i ≤ 1 := by
    unfold mark bad
    split_ifs <;> norm_num
  have h := greedy_charge (z := z) (fun _ => abs_nonneg _) hm
    (show 0 ≤ ε*b by positivity) 0 (n+1-b) (by
      intro j _ _ hj
      have hjn : j+l ≤ n := by
        by_contra h'
        exact hj (if_neg h')
      have hbad : ¬ Good u t ε j l := by
        intro hg
        exact hj (by simp [mark, hjn, bad, hg])
      obtain ⟨w,hw,hw',hc⟩ := witness_charge hu ht he hb hl hbad
      exact ⟨w,hw,by omega,hc⟩)
  have hs : starts n l ⊆ starts n b := by
    intro i hi
    have := mem_starts.mp hi
    exact mem_starts.mpr (by omega)
  have hmark : ∑ i ∈ starts n l, bad u t ε l i ≤ ∑ i ∈ starts n b, mark i := by
    calc
      _ = ∑ i ∈ starts n l, mark i :=
        sum_congr rfl fun i hi => (if_pos (mem_starts.mp hi)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => hn _
  refine (mul_le_mul_of_nonneg_left hmark (by positivity : 0 ≤ ε*b)).trans ?_
  simpa only [starts, segment, Nat.zero_add, absCost, z] using h

end SliceWindows
