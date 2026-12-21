import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Propagation of a two-atom remainder up to the first exit

The coordinates are the largest mass a, the relative gap u and the
remaining tail ratio q. The second tail moment may vary at each step.
Only steps starting before the first exit have to follow the update.
-/

noncomputable section

namespace SharpRemainder.GapExit

structure State where
  a : ℝ
  u : ℝ
  q : ℝ

def State.gap (x : State) : ℝ := x.u + x.q

def State.factor (x : State) : ℝ := 1 - x.a * (1 - x.u + x.q)

def State.h (x : State) : ℝ := x.a / x.factor

def State.weight (x : State) : ℝ := x.a ^ 3 * x.u * x.q * x.gap ^ 2

/-- A small-mass region. The bound on the gap is imposed only before exit. -/
structure Valid (x : State) : Prop where
  a0 : 0 ≤ x.a
  a1 : x.a ≤ 1 / 3
  u0 : 0 ≤ x.u
  q0 : 0 ≤ x.q

/-- The first two ratios of the exact update, with any admissible second moment. -/
structure Update (x y : State) : Prop where
  mass : y.a = x.a * x.factor
  leader : y.u = x.u * (1 + x.h - x.h * x.u)
  tail : ∃ z : ℝ, 0 ≤ z ∧ z ≤ x.q ^ 2 ∧ y.q = (1 - x.h) * x.q + x.h * z

/-- All information propagated to the next state, including an exit state. -/
structure Control (x y : State) : Prop where
  valid : Valid y
  mass_drop : y.a + x.a ^ 2 / 2 ≤ x.a
  tail_le : y.q ≤ x.q
  shrink : y.weight ≤ (1 - x.a / 2) * x.weight

variable {x y : State}

theorem Valid.gap_nonneg (hx : Valid x) : 0 ≤ x.gap := add_nonneg hx.u0 hx.q0

theorem Valid.weight_nonneg (hx : Valid x) : 0 ≤ x.weight :=
  mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hx.a0 3) hx.u0) hx.q0)
    (sq_nonneg _)

private theorem cubic_bound {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ 1 / 32) :
    (1 + z) ^ 3 ≤ 1 + 4 * z := by
  have h₂ := mul_le_mul_of_nonneg_right hu hz
  have h₃ := mul_le_mul_of_nonneg_right hu (sq_nonneg z)
  linarith only [hz, h₂, h₃]

private theorem contraction_factor {a e q : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1 / 3) (he : 0 ≤ e) (he' : e ≤ 1 / 32)
    (hq : q ≤ e) (hn : 0 ≤ 1 - a * (1 - q)) :
    (1 + a * e) ^ 3 * (1 - a * (1 - q)) ≤ 1 - a / 2 := by
  have hae : a * e ≤ 1 / 32 :=
    (mul_le_of_le_one_left he (by linarith)).trans he'
  have hu := mul_le_mul_of_nonneg_right (cubic_bound (mul_nonneg ha he) hae) hn
  have hsmall : 0 ≤ 1 - q := by linarith
  have cross := mul_nonneg (mul_nonneg (sq_nonneg a) he) hsmall
  linarith only [hu, cross, ha, mul_le_mul_of_nonneg_left hq ha,
    mul_le_mul_of_nonneg_left he' ha]

/-- The cubic power of a absorbs three factors of 1+h from the ratios.
The final contraction uses the remaining decrease of q. -/
theorem one_step {e : ℝ} (hx : Valid x) (hs : x.gap ≤ e) (he : e ≤ 1 / 32)
    (hr : Update x y) : Control x y := by
  have ha := hx.a0
  have ha' := hx.a1
  have hu := hx.u0
  have hq := hx.q0
  have he0 := hx.gap_nonneg.trans hs
  have hue : x.u ≤ e := (le_add_of_nonneg_right hq).trans hs
  have hqe : x.q ≤ e := (le_add_of_nonneg_left hu).trans hs
  have hf : x.a < x.factor := by
    unfold State.factor
    linarith only [ha', ha, mul_nonneg ha hu,
      mul_le_mul_of_nonneg_left (hqe.trans he) ha]
  have hf0 := ha.trans_lt hf
  have hh0 : 0 ≤ x.h := div_nonneg ha hf0.le
  have hh1 : x.h ≤ 1 := (div_le_one hf0).2 hf.le
  have hfh : x.factor * x.h = x.a := mul_div_cancel₀ x.a hf0.ne'
  have hah : x.a ≤ x.h := by
    have hfs : x.factor ≤ 1 := by
      unfold State.factor
      exact sub_le_self _ (mul_nonneg ha (by linarith))
    exact hfh ▸ (show x.factor * x.h ≤ x.h from mul_le_of_le_one_left hh0 hfs)
  have hy := hr.mass
  have hya : 0 ≤ y.a := hy.symm ▸ mul_nonneg ha hf0.le
  have hdrop : y.a + x.a ^ 2 / 2 ≤ x.a := by
    rw [hy, State.factor]
    linarith only [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - x.u + x.q by
      linarith) (sq_nonneg x.a)]
  have hyu : 0 ≤ y.u := by
    rw [hr.leader]
    exact mul_nonneg hu (by linarith [mul_nonneg hh0 (show 0 ≤ 1 - x.u by linarith)])
  have hub : y.u ≤ x.u * (1 + x.h) := by
    rw [hr.leader]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hh0 hu)) hu
  obtain ⟨z, hz, hz', hzq⟩ := hr.tail
  have hyq : 0 ≤ y.q := by
    rw [hzq]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hh1) hq) (mul_nonneg hh0 hz)
  have hqfactor : 0 ≤ 1 - x.a * (1 - x.q) := by linarith [mul_nonneg ha hq]
  have hqb : y.q ≤ x.q * (1 - x.a * (1 - x.q)) := by
    rw [hzq]
    have hsq := mul_nonneg hq (show 0 ≤ 1 - x.q by linarith)
    linarith only [mul_le_mul_of_nonneg_left hz' hh0,
      mul_le_mul_of_nonneg_right hah hsq]
  have hqle : y.q ≤ x.q := hqb.trans
    (mul_le_of_le_one_right hq (sub_le_self _ (mul_nonneg ha (by linarith))))
  have hgb : y.gap ≤ x.gap * (1 + x.h) := by
    unfold State.gap
    linarith only [hub, hqle, mul_nonneg hq hh0]
  have hvalid : Valid y := ⟨hya, by linarith [sq_nonneg x.a], hyu, hyq⟩
  refine ⟨hvalid, hdrop, hqle, ?_⟩
  have hblock : y.a * (1 + x.h) ≤ x.a * (1 + x.a * e) := by
    rw [hy, mul_assoc, mul_add x.factor, mul_one, hfh]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold State.factor
    linarith only [mul_le_mul_of_nonneg_left hue ha, mul_nonneg ha hq]
  have h1 : 0 ≤ 1 + x.h := by linarith
  have hg0 := hx.gap_nonneg
  calc
    y.weight ≤ y.a ^ 3 * (x.u * (1 + x.h)) * (x.q * (1 - x.a * (1 - x.q))) *
        (x.gap * (1 + x.h)) ^ 2 := by
      unfold State.weight
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hub (pow_nonneg hya 3))
        hqb hyq (by positivity)) (pow_le_pow_left₀ hvalid.gap_nonneg hgb 2)
        (sq_nonneg _) (by positivity)
    _ = ((y.a * (1 + x.h)) ^ 3 * (1 - x.a * (1 - x.q))) *
        (x.u * x.q * x.gap ^ 2) := by ring
    _ ≤ ((x.a * (1 + x.a * e)) ^ 3 * (1 - x.a * (1 - x.q))) *
        (x.u * x.q * x.gap ^ 2) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hya h1) hblock 3)
          hqfactor) (by positivity)
    _ = ((1 + x.a * e) ^ 3 * (1 - x.a * (1 - x.q))) * x.weight := by
      unfold State.weight
      ring
    _ ≤ (1 - x.a / 2) * x.weight := mul_le_mul_of_nonneg_right
      (contraction_factor ha ha' he0 he hqe hqfactor) hx.weight_nonneg

/-- Every state strictly before n is in the gap interval. The endpoint n
may be the first state outside. -/
def Before (X : ℕ → State) (e : ℝ) (n : ℕ) : Prop :=
  ∀ k < n, (X k).gap ≤ e

/-- No regularity assumption is imposed on the sequence after the exit. -/
structure Travel (X : ℕ → State) (e : ℝ) : Prop where
  positive : 0 < e
  small : e ≤ 1 / 32
  valid : Valid (X 0)
  start : (X 0).gap ≤ e / 2
  move : ∀ n, Before X e (n + 1) → Update (X n) (X (n + 1))

variable {X : ℕ → State} {e : ℝ} {n : ℕ}

theorem Before.prev (hn : Before X e (n + 1)) : Before X e n :=
  fun k hk => hn k (Nat.lt_succ_of_lt hk)

theorem Travel.valid_at (h : Travel X e) (hn : Before X e n) : Valid (X n) := by
  induction n with
  | zero => exact h.valid
  | succ k ih =>
    exact (one_step (ih hn.prev) (hn k k.lt_succ_self) h.small (h.move k hn)).valid

theorem Travel.step (h : Travel X e) (hn : Before X e (n + 1)) :
    Control (X n) (X (n + 1)) :=
  one_step (h.valid_at hn.prev) (hn n n.lt_succ_self) h.small (h.move n hn)

theorem Travel.tail_at (h : Travel X e) (hn : Before X e n) : (X n).q ≤ e / 2 := by
  induction n with
  | zero => exact (le_add_of_nonneg_left h.valid.u0).trans h.start
  | succ k ih => exact (h.step hn).tail_le.trans (ih hn.prev)

/-- Quantitative mass decay up to and including the endpoint. -/
theorem Travel.mass_budget (h : Travel X e) (hn : Before X e n) :
    (n : ℝ) * (X n).a ^ 2 + 2 * (X n).a ≤ 2 * (X 0).a := by
  induction n with
  | zero => simp
  | succ k ih =>
    have s := h.step hn
    have hd := s.mass_drop
    have hm : (X (k + 1)).a ≤ (X k).a := by linarith [sq_nonneg (X k).a]
    have hs := pow_le_pow_left₀ s.valid.a0 hm 2
    rw [Nat.cast_succ]
    linarith only [ih hn.prev, hd, hs, mul_le_mul_of_nonneg_left hs
      (Nat.cast_nonneg (α := ℝ) k)]

/-- The weighted sum retains the terminal weight. It will pay for the
crude terminal bound on a first exit. -/
theorem Travel.sum_before_exit (h : Travel X e) (hn : Before X e n) :
    (∑ i ∈ Finset.range n, (X i).a * (X i).weight) + 2 * (X n).weight ≤
      2 * (X 0).weight := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih hn.prev, (h.step hn).shrink]

/-- A one-step residual bound, used up to the step into the exit. -/
def Defect (X : ℕ → State) (e : ℝ) (E : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ k, Before X e (k + 1) →
    |E k - E (k + 1)| ≤ C * ((X k).a * (X k).weight)

/-- A rough error bound, also available at the exit state itself. -/
def Coarse (X : ℕ → State) (e : ℝ) (E : ℕ → ℝ) (B : ℝ) : Prop :=
  ∀ k, Before X e k → |E k| ≤ B * ((X k).a ^ 3 * (X k).q)

variable {E : ℕ → ℝ} {C B : ℝ}

theorem Defect.telescope (hr : Defect X e E C) (hn : Before X e n) :
    |E 0 - E n| ≤ C * ∑ i ∈ Finset.range n, (X i).a * (X i).weight := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    exact (abs_sub_le (E 0) (E k) (E (k + 1))).trans (add_le_add (ih hn.prev) (hr k hn))

theorem Travel.finite_error (h : Travel X e) (hn : Before X e n) (hc : 0 ≤ C)
    (hr : Defect X e E C) : |E 0| ≤ 2 * C * ((X 0).weight - (X n).weight) + |E n| := by
  have cost := mul_le_mul_of_nonneg_left (h.sum_before_exit hn) hc
  have bd := abs_sub_le (E 0) (E n) 0
  rw [sub_zero, sub_zero] at bd
  linarith only [bd, hr.telescope hn, cost]

theorem Travel.weight_at (h : Travel X e) (hn : Before X e n) :
    (X n).weight ≤ (X 0).weight := by
  induction n with
  | zero => exact le_rfl
  | succ k ih =>
    have v := h.valid_at hn.prev
    exact (h.step hn).shrink.trans ((mul_le_of_le_one_left v.weight_nonneg
      (sub_le_self _ (by linarith only [v.a0]))).trans (ih hn.prev))

/-- When the gap has crossed e, q is at most e/2. In particular the
rough bound has enough powers of the gap at the endpoint. -/
theorem Travel.exit_coarse (h : Travel X e) (hn : Before X e n)
    (hout : e < (X n).gap) (hb : 0 ≤ B) (ht : Coarse X e E B) :
    |E n| ≤ 2 * B / e ^ 3 * (X n).weight := by
  have v := h.valid_at hn
  have he := h.positive
  have hu : e ≤ 2 * (X n).u := by
    unfold State.gap at hout
    linarith only [h.tail_at hn, hout]
  have hgap : e * e ^ 2 ≤ 2 * (X n).u * (X n).gap ^ 2 :=
    mul_le_mul hu (pow_le_pow_left₀ he.le hout.le 2) (sq_nonneg _)
      (he.le.trans hu)
  apply (ht n hn).trans
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (pow_pos he 3)).2
  have hmul := mul_le_mul_of_nonneg_left hgap
    (mul_nonneg hb (mul_nonneg (pow_nonneg v.a0 3) v.q0))
  unfold State.weight
  linarith only [hmul]

theorem Travel.first_exit (h : Travel X e) (hn : Before X e n)
    (hout : e < (X n).gap) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hr : Defect X e E C) (ht : Coarse X e E B) :
    |E 0| ≤ max (2 * C) (2 * B / e ^ 3) * (X 0).weight := by
  let D := max (2 * C) (2 * B / e ^ 3)
  have h₁ : 2 * C ≤ D := le_max_left _ _
  have h₂ : 2 * B / e ^ 3 ≤ D := le_max_right _ _
  have hp := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr (h.weight_at hn))
  have hf := mul_le_mul_of_nonneg_right h₂ (h.valid_at hn).weight_nonneg
  change |E 0| ≤ D * (X 0).weight
  linarith only [h.finite_error hn hc hr, h.exit_coarse hn hout hb ht, hp, hf]

/-- No limiting assumption on the gap or on the terminal error is required. -/
theorem Travel.terminal_rate (h : Travel X e) (hn : Before X e n)
    (hb : 0 ≤ B) (ht : Coarse X e E B) :
    (n : ℝ) * |E n| ≤ B * (2 * (X 0).a) := by
  have v := h.valid_at hn
  have hq : (X n).q ≤ 1 := by linarith only [h.tail_at hn, h.small]
  have hprod : (X n).a * (X n).q ≤ 1 :=
    (mul_le_of_le_one_right v.a0 hq).trans (by linarith only [v.a1])
  have hc : (X n).a ^ 3 * (X n).q ≤ (X n).a ^ 2 := by
    linarith only [mul_le_of_le_one_right (sq_nonneg (X n).a) hprod]
  have ht' := (ht n hn).trans (mul_le_mul_of_nonneg_left hc hb)
  have hdec : (n : ℝ) * (X n).a ^ 2 ≤ 2 * (X 0).a := by
    linarith only [h.mass_budget hn, v.a0]
  linarith only [mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hdec hb]

/-- The orbit remaining in the gap interval pays no terminal constant. -/
theorem Travel.no_exit (h : Travel X e) (hall : ∀ k, (X k).gap ≤ e)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hr : Defect X e E C) (ht : Coarse X e E B) :
    |E 0| ≤ 2 * C * (X 0).weight := by
  by_contra hneg
  have hd : 0 < |E 0| - 2 * C * (X 0).weight := sub_pos.mpr (lt_of_not_ge hneg)
  obtain ⟨m, hm⟩ := exists_nat_gt (B * (2 * (X 0).a) / (|E 0| - 2 * C * (X 0).weight))
  have hm' := (div_lt_iff₀ hd).1 hm
  have hpre : Before X e m := fun k _ => hall k
  have hdiff : |E 0| - 2 * C * (X 0).weight ≤ |E m| := by
    linarith only [h.finite_error hpre hc hr,
      mul_nonneg hc (h.valid_at hpre).weight_nonneg]
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hdiff
    (Nat.cast_nonneg (α := ℝ) m)).trans (h.terminal_rate hpre hb ht))) hm'

theorem Travel.error_bound (h : Travel X e) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (hr : Defect X e E C) (ht : Coarse X e E B) :
    |E 0| ≤ max (2 * C) (2 * B / e ^ 3) * (X 0).weight := by
  classical
  by_cases hx : ∃ k, e < (X k).gap
  · have hpre : Before X e (Nat.find hx) :=
      fun k hk => le_of_not_gt (Nat.find_min hx hk)
    exact h.first_exit hpre (Nat.find_spec hx) hc hb hr ht
  · have hall : ∀ k, (X k).gap ≤ e := fun k => le_of_not_gt (fun hk => hx ⟨k, hk⟩)
    exact (h.no_exit hall hc hb hr ht).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) h.valid.weight_nonneg)

/-- The paper's strong model estimate from its analytic inputs.
Y is the exact remainder, P the model, R the one-step source.
The residual bound is needed strictly before exit. The rough bounds,
including at the first exit, have no factors of the gap u or its sum
with q. -/
theorem strong_model (h : Travel X e) (Y P R : ℕ → ℝ)
    {A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (exact_rec : ∀ k, Before X e (k + 1) → Y k = R k + Y (k + 1))
    (residual : ∀ k, Before X e (k + 1) →
      |R k + P (k + 1) - P k| ≤
        C * ((X k).a ^ 4 * (X k).u * (X k).q * ((X k).u + (X k).q) ^ 2))
    (exact_rough : ∀ k, Before X e k → |Y k| ≤ A * ((X k).a ^ 3 * (X k).q))
    (model_rough : ∀ k, Before X e k → |P k| ≤ B * ((X k).a ^ 3 * (X k).q)) :
    |Y 0 - P 0| ≤ max (2 * C) (2 * (A + B) / e ^ 3) *
      ((X 0).a ^ 3 * (X 0).u * (X 0).q * ((X 0).u + (X 0).q) ^ 2) := by
  let err := fun k => Y k - P k
  have hd : Defect X e err C := by
    intro k hk
    have hh : err k - err (k + 1) = R k + P (k + 1) - P k := by
      dsimp [err]
      rw [exact_rec k hk]
      ring
    rw [hh]
    apply (residual k hk).trans
    unfold State.weight State.gap
    exact le_of_eq (by ring)
  have ht : Coarse X e err (A + B) := by
    intro k hk
    have ht' := abs_sub_le (Y k) 0 (P k)
    rw [sub_zero, zero_sub, abs_neg] at ht'
    exact ht'.trans ((add_le_add (exact_rough k hk) (model_rough k hk)).trans
      (le_of_eq (add_mul A B _).symm))
  exact h.error_bound hc (add_nonneg ha hb) hd ht

end SharpRemainder.GapExit
