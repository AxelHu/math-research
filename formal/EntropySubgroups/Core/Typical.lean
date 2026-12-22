import EntropySubgroups.Core.Deviation

/-!
# A common typical set for the signal and the sum

A single cost controls both the information of a point and its average
effect on the information of a second copy. For each pair of typical
points, a second use of the same averaging argument bounds the correlation
of the sum law at their difference.
-/

noncomputable section

open Finset Real

namespace EntropySubgroups.Core

variable {G : Type*} [Fintype G]

/-- If the mean cost is at most half the budget, any nonnegative measure
dominating the law on the affordable labels has mass at least one half. -/
private theorem half_mass (p u f : G → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hu : ∀ x, 0 ≤ u x) (hf : ∀ x, 0 ≤ f x)
    {t : ℝ} (ht : 0 < t) (hmean : ∑ x, p x * u x ≤ t/2)
    (hgood : ∀ x, 0 < p x → u x ≤ t → p x ≤ f x) :
    1/2 ≤ ∑ x, f x := by
  have h (x) : t * p x ≤ t * f x + p x * u x := by
    have h0 := mul_nonneg ht.le (hf x)
    rcases (hp x).eq_or_lt with hx | hx
    · simpa only [← hx, zero_mul, mul_zero, add_zero] using h0
    rcases le_total (u x) t with hx' | hx'
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hgood x hx hx') ht.le)
        (mul_nonneg hx.le (hu x))
    · rw [mul_comm]
      exact le_add_of_nonneg_of_le h0 (mul_le_mul_of_nonneg_left hx' hx.le)
  have ht' := sum_le_sum (s := univ) (fun x _ => h x)
  rw [← mul_sum, hp1, mul_one, sum_add_distrib, ← mul_sum] at ht'
  apply le_of_mul_le_mul_left _ ht
  linarith only [ht', hmean]

variable [AddCommGroup G]

/-- Pointwise information and conditional mean information change. -/
structure Typical (p q : G → ℝ) (H b : ℝ) (A : Finset G) : Prop where
  half : 1/2 ≤ ∑ x ∈ A, p x
  pos : ∀ x ∈ A, 0 < p x
  center : ∀ x ∈ A, |-log (p x) - H| ≤ b
  change : ∀ x ∈ A, row p q x ≤ b/8

variable {p q : G → ℝ} {H b : ℝ}

theorem exists_typical (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hb : 0 < b) (hcenter : ∑ x, p x * |-log (p x) - H| ≤ b/50)
    (hchange : ∑ x, p x * row p q x ≤ b/100) :
    ∃ A : Finset G, Typical p q H b A := by
  classical
  let cost (x : G) := |-log (p x) - H| + row p q x
  let A := univ.filter (fun x => 0 < p x ∧ cost x ≤ b/8)
  have hm : ∑ x, p x * cost x ≤ (b/8)/2 := by
    simp only [cost, mul_add, sum_add_distrib]
    linarith only [hcenter, hchange, hb]
  have ha (x) (hx : x ∈ A) : 0 < p x ∧ cost x ≤ b/8 := (mem_filter.mp hx).2
  refine ⟨A, ?_, fun x hx => (ha x hx).1, ?_, ?_⟩
  · have h := half_mass p cost (fun x => if x ∈ A then p x else 0) hp hp1
      (fun x => add_nonneg (abs_nonneg _) (row_nonneg q hp x))
      (fun x => by dsimp only; split <;> simp [hp x]) (by positivity) hm (fun x hpos hcost => by
        dsimp only
        rw [if_pos (show x ∈ A from mem_filter.mpr ⟨mem_univ _, hpos, hcost⟩)])
    simpa only [sum_ite_mem, univ_inter] using h
  · intro x hx
    have hc := (ha x hx).2
    unfold cost at hc
    linarith only [hc, hb, row_nonneg q hp x]
  · intro x hx
    exact (le_add_of_nonneg_left (abs_nonneg _)).trans (ha x hx).2

/-- Overlap mass of two translates of q. -/
def correlation (q : G → ℝ) (d : G) : ℝ := ∑ x, q (d+x) * q x

theorem correlation_total (hq : ∑ x, q x = 1) : ∑ d, correlation q d = 1 := by
  unfold correlation
  rw [sum_comm]
  have h (x : G) : ∑ d, q (d+x) = 1 := (Equiv.sum_comp (Equiv.addRight x) q).trans hq
  simp only [← sum_mul, h, one_mul, hq]

private theorem pointwise_overlap {u v t : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (hc : |-log u - H| + |log u - log v| + |log u - log t| ≤ b) :
    u ≤ exp (H+b) * (v*t) := by
  have hlog : log u ≤ (H+b) + (log v + log t) := by
    linarith only [hc, le_abs_self (-log u - H), le_abs_self (log u - log v),
      le_abs_self (log u - log t)]
  exact (exp_log hu).symm.trans_le ((exp_le_exp.mpr hlog).trans_eq (by
    rw [exp_add (H+b), exp_add (log v), exp_log hv, exp_log ht]))

/-- A single typicality event for the varying point y suffices for both
translates. The log relation gives a factor exp(H+b), without estimating
the cardinality of any second typical set. -/
theorem Typical.correlation_lower {A : Finset G} (hA : Typical p q H b A)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hq : ∀ x, 0 ≤ q x)
    (hpos : ∀ x y, 0 < p x → 0 < p y → 0 < q (x+y))
    (hb : 0 < b) (hcenter : ∑ x, p x * |-log (p x) - H| ≤ b/50)
    {a c : G} (ha : a ∈ A) (hc : c ∈ A) :
    1/2 ≤ exp (H+b) * correlation q (a-c) := by
  let cost (y : G) := |-log (p y) - H| + |log (p y) - log (q (a+y))| +
    |log (p y) - log (q (c+y))|
  have hmean : ∑ y, p y * cost y ≤ b/2 := by
    simp only [cost, mul_add, sum_add_distrib]
    have ha' := hA.change a ha
    have hc' := hA.change c hc
    unfold row at ha' hc'
    linarith only [hcenter, ha', hc', hb]
  have h := half_mass p cost (fun y => exp (H+b) * (q (a+y) * q (c+y))) hp hp1
    (fun _ => add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _))
    (fun _ => mul_nonneg (exp_pos _).le (mul_nonneg (hq _) (hq _))) hb hmean
    (fun y hy hcost => pointwise_overlap hy (hpos _ _ (hA.pos a ha) hy)
      (hpos _ _ (hA.pos c hc) hy) hcost)
  rw [← mul_sum] at h
  refine h.trans_eq (congrArg (exp (H+b) * ·) ?_)
  unfold correlation
  refine Fintype.sum_equiv (Equiv.addLeft c) _ _ (fun y => ?_)
  change q (a+y) * q (c+y) = q (a-c + (c+y)) * q (c+y)
  rw [← add_assoc, sub_add_cancel]

end EntropySubgroups.Core
