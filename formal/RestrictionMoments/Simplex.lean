import RestrictionMoments.Dictionaries

/-!
# An exact upper count for the logarithmic simplex

The proof is discrete. Split according to one exponent and cover the
remaining slices with consecutive power increments. Distinct or prime
generators are unnecessary for this upper estimate.
-/

namespace RestrictionMoments

noncomputable section
open MeasureTheory SemigroupLimits Real Filter Finset
open scoped Topology

theorem slice_power {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (n : ℕ) :
    ((n : ℝ)+1) * b * x^n ≤ (x+b)^(n+1) - x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx (le_add_of_nonneg_right hb) (n+1)) hb
    push_cast
    rw [pow_succ (x+b) (n+1), pow_succ x (n+1)]
    rw [pow_succ x n] at *
    linarith

theorem sum_increments (q : ℕ → ℝ) (hq : Antitone q) (hp : ∀ n, 0 ≤ q n)
    (t : Finset ℕ) :
    ∑ n ∈ t, (q n - q (n+1)) ≤ q 0 := by
  have ht : t ⊆ range (t.sup id + 1) :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  apply (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ =>
    sub_nonneg.mpr (hq (Nat.le_succ i)))).trans
  rw [sum_range_sub']
  exact sub_le_self _ (hp _)

variable {J E : Type*} (w : J → ℝ) (a : E → J → ℕ)

def simplexWeight (u : Finset J) := ((u.card.factorial : ℕ) : ℝ) * ∏ j ∈ u, w j

theorem simplex_count (u : Finset J) (hw : ∀ j ∈ u, 0 < w j)
    (s : Finset E) (L : ℝ) (hL : 0 ≤ L)
    (hs : ∀ t ∈ s, (∑ j ∈ u, (a t j : ℝ) * w j) ≤ L)
    (hi : ∀ t ∈ s, ∀ v ∈ s, (∀ j ∈ u, a t j = a v j) → t = v) :
    (s.card : ℝ) * simplexWeight w u ≤ (L + ∑ j ∈ u, w j)^u.card := by
  classical
  induction u using Finset.induction_on generalizing s L with
  | empty =>
    have h : s.card ≤ 1 := card_le_one.mpr (fun x hx y hy => hi x hx y hy (by simp))
    simpa [simplexWeight] using (Nat.cast_le.mpr h : (s.card : ℝ) ≤ (↑(1:ℕ) : ℝ))
  | insert i u hu ih =>
    have hb := hw i (mem_insert_self i u)
    have hpos (j) (hj : j ∈ u) := hw j (mem_insert_of_mem hj)
    let B := L + ∑ j ∈ u, w j
    have huw : 0 ≤ ∑ j ∈ u, w j := sum_nonneg (fun j hj => (hpos j hj).le)
    let P (n : ℕ) := (max 0 (B + w i - (n : ℝ)*w i))^(u.card+1)
    have hP : Antitone P := by
      intro n m h
      apply pow_le_pow_left₀ (le_max_left _ _)
      exact max_le_max le_rfl (sub_le_sub_left (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr h) hb.le) _)
    have hP₀ (n) : 0 ≤ P n := pow_nonneg (le_max_left _ _) _
    have htop : (L + ∑ j ∈ insert i u, w j)^(insert i u).card = P 0 := by
      unfold P
      rw [sum_insert hu, card_insert_of_notMem hu, Nat.cast_zero,
        zero_mul, sub_zero, max_eq_right (show 0 ≤ B + w i by unfold B; linarith)]
      unfold B
      congr 1
      ring
    let f (t) := a t i
    let g (n) := s.filter (fun t => f t = n)
    let T := s.image f
    have hsum : s.card = ∑ n ∈ T, (g n).card :=
      card_eq_sum_card_image f s
    rw [htop, hsum, Nat.cast_sum, sum_mul]
    refine le_trans ?_ (sum_increments P hP hP₀ T)
    refine sum_le_sum fun n hn => ?_
    have hslice (t) (ht : t ∈ g n) : (∑ j ∈ u, (a t j : ℝ)*w j) ≤ L - n*w i := by
      obtain ⟨hts,htn⟩ := mem_filter.mp ht
      have h := hs t hts
      change a t i = n at htn
      rw [sum_insert hu, htn] at h
      linarith
    have hz : 0 ≤ L - (n:ℝ)*w i := by
      obtain ⟨t,ht,hf⟩ := mem_image.mp hn
      have htn : t ∈ g n := mem_filter.mpr ⟨ht,hf⟩
      exact le_trans (sum_nonneg (fun j hj => mul_nonneg
        (Nat.cast_nonneg _) (hpos j hj).le)) (hslice t htn)
    have he := ih hpos (g n) (L - n*w i) hz hslice (by
      intro t ht v hv he
      obtain ⟨hts,htn⟩ := mem_filter.mp ht
      obtain ⟨hvs,hvn⟩ := mem_filter.mp hv
      apply hi t hts v hvs
      intro j hj
      rcases mem_insert.mp hj with rfl|hu'
      · exact htn.trans hvn.symm
      · exact he j hu')
    let x := L - n*w i + ∑ j ∈ u, w j
    have hx : 0 ≤ x := add_nonneg hz huw
    have h₁ : B + w i - (n:ℝ)*w i = x + w i := by unfold B x; ring
    have h₂ : B + w i - (↑(n+1 : ℕ):ℝ)*w i = x := by unfold B x; push_cast; ring
    have hvol : simplexWeight w (insert i u) = ((u.card : ℝ)+1) * w i * simplexWeight w u := by
      unfold simplexWeight
      rw [prod_insert hu, card_insert_of_notMem hu, Nat.factorial_succ]
      push_cast
      ring
    rw [hvol, show P n = (x+w i)^(u.card+1) from by
      unfold P; rw [h₁, max_eq_right (add_nonneg hx hb.le)],
      show P (n+1) = x^(u.card+1) from by unfold P; rw [h₂, max_eq_right hx]]
    apply le_trans _ (slice_power hx hb.le u.card)
    calc
      _ = ((u.card : ℝ)+1)*w i*((g n).card * simplexWeight w u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)

def generated (p : J → ℕ) (u : Finset J) : Set ℤ :=
  {k | ∃ f : J → ℕ, ∏ j ∈ u, (p j : ℤ)^f j = k}

variable {p : J → ℕ} {u : Finset J}

theorem generated_positive (hp : ∀ j ∈ u, 1 < p j) :
    ∀ k ∈ generated p u, 0 < k := by
  rintro k ⟨f,rfl⟩
  apply prod_pos
  intro j hj
  exact pow_pos (by exact_mod_cast (zero_lt_one.trans (hp j hj))) _

theorem generated_count (hp : ∀ j ∈ u, 1 < p j)
    {k : ℕ} (hk : 1 ≤ k) {s : Finset ℤ} (hs : (s : Set ℤ) ⊆ generated p u)
    (h : ∀ t ∈ s, t ≤ k) :
    (s.card : ℝ) * simplexWeight (fun i => log (p i)) u ≤
      (log k + ∑ i ∈ u, log (p i))^u.card := by
  choose a ha using (show ∀ t : ↥s, ∃ f : J → ℕ, ∏ j ∈ u, (p j : ℤ)^f j = t.val
    from fun t => hs t.property)
  have hlog (i) (hi : i ∈ u) : 0 < log (p i) :=
    log_pos (by exact_mod_cast hp i hi)
  have he (t : ↥s) : (∑ j ∈ u, (a t j : ℝ) * log (p j)) ≤ log k := by
    have hx : (∏ j ∈ u, (p j : ℝ)^a t j) = (t.val : ℝ) := by exact_mod_cast ha t
    have h₀ (j) (hj : j ∈ u) : (p j : ℝ) ^ a t j ≠ 0 := by
      have hp' : 1 < (p j : ℝ) := by exact_mod_cast hp j hj
      positivity
    simp_rw [← log_pow]
    rw [← log_prod h₀, hx]
    exact log_le_log (by exact_mod_cast generated_positive hp _ (hs t.property))
      (by exact_mod_cast h t.val t.property)
  have hi (t : ↥s) (_ : t ∈ univ) (v : ↥s) (_ : v ∈ univ)
      (hh : ∀ j ∈ u, a t j = a v j) : t = v := by
    apply Subtype.ext
    rw [← ha t, ← ha v]
    exact prod_congr rfl fun j hj => by rw [hh j hj]
  simpa only [card_univ, Fintype.card_coe] using
    simplex_count (fun i => log (p i)) a u hlog univ (log k)
      (log_nonneg (by exact_mod_cast hk)) (fun t _ => he t) hi

end
end RestrictionMoments
