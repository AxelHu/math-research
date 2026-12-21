import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Identifying the density by adjacent intervals

This file isolates the final argument of Section 8 of the rough-barrier
supplement to Preprint 316. The limits of interval masses and single-success
probabilities are inputs. We first pass to the limit in the terminal
generation for a fixed finite row, then remove the endpoint factor by using
arbitrarily long rows, and only then let the interval scale tend to zero.
-/

noncomputable section

open Filter Finset Real Topology

namespace BarrierPhase.Density

/-- One row of adjacent ratios, at a fixed scale η and fixed length k.
The two comparison sequences encode separate vanishing errors at each
index. No convergence of the ratios themselves is required. -/
def RatioWindow (r C η : ℝ) (k : ℕ) : Prop :=
  ∃ (R : ℕ → ℕ → ℝ) (Δ : ℕ → ℝ),
    Tendsto Δ atTop (𝓝 ((k : ℝ) * η)) ∧
    (∀ᶠ n in atTop, exp (-Δ n) / C ≤ ∏ i ∈ range k, R n i ∧
      (∏ i ∈ range k, R n i) ≤ C * exp (-Δ n)) ∧
    ∀ i < k, ∃ l u : ℕ → ℝ,
      Tendsto l atTop (𝓝 (1 - η * r)) ∧
      Tendsto u atTop (𝓝 ((1 + η * r)⁻¹)) ∧
      ∀ᶠ n in atTop, l n ≤ R n i ∧ R n i ≤ u n

variable {r C η : ℝ} {k : ℕ}

/-- Limit in n for fixed k. Eventual positivity follows from the lower
comparison once η is small enough. -/
theorem RatioWindow.powers (h : RatioWindow r C η k) (hC : 0 < C)
    (hsmall : 0 < 1 - η * r) :
    (1 - η * r) ^ k ≤ C * exp (-η) ^ k ∧
    exp (-η) ^ k ≤ C * ((1 + η * r)⁻¹) ^ k := by
  obtain ⟨R, Δ, hΔ, hprod, hbr⟩ := h
  choose! l u hl hu hpoint using hbr
  have hL : Tendsto (fun n => ∏ i ∈ range k, l i n) atTop (𝓝 ((1 - η * r) ^ k)) := by
    simpa only [prod_const, card_range] using
      tendsto_finset_prod (f := l) (a := fun _ => 1 - η * r) (range k)
        (fun i hi => hl i (mem_range.mp hi))
  have hU : Tendsto (fun n => ∏ i ∈ range k, u i n) atTop (𝓝 (((1 + η * r)⁻¹) ^ k)) := by
    simpa only [prod_const, card_range] using
      tendsto_finset_prod (f := u) (a := fun _ => (1 + η * r)⁻¹) (range k)
        (fun i hi => hu i (mem_range.mp hi))
  have hE : Tendsto (fun n => exp (-Δ n)) atTop (𝓝 (exp (-η) ^ k)) := by
    simpa only [← mul_neg, exp_nat_mul] using hΔ.neg.rexp
  have hall : ∀ᶠ n in atTop, ∀ i ∈ range k,
      0 < l i n ∧ l i n ≤ R n i ∧ R n i ≤ u i n := by
    apply (eventually_all_finset (range k)).mpr
    intro i hi
    have hik := mem_range.mp hi
    exact ((hl i hik).eventually_const_lt hsmall).and (hpoint i hik)
  constructor
  · apply le_of_tendsto_of_tendsto hL (hE.const_mul C)
    filter_upwards [hall, hprod] with n hn hpn
    exact (prod_le_prod (fun i hi => (hn i hi).1.le)
      (fun i hi => (hn i hi).2.1)).trans hpn.2
  · apply (div_le_iff₀' hC).mp
    apply le_of_tendsto_of_tendsto (hE.div_const C) hU
    filter_upwards [hall, hprod] with n hn hpn
    exact hpn.1.trans (prod_le_prod (fun i hi => (hn i hi).1.le.trans (hn i hi).2.1)
      (fun i hi => (hn i hi).2.2))

private theorem remove_factor {x y : ℝ} (hC : 1 ≤ C) (hy : 0 < y)
    (h : ∀ k : ℕ, 1 ≤ k → x ^ k ≤ C * y ^ k) : x ≤ y := by
  by_contra! hxy
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C ((one_lt_div hy).mpr hxy)
  have hpos : 1 ≤ k := by
    by_contra! hzero
    rw [show k = 0 by omega, pow_zero] at hk
    exact hC.not_gt hk
  rw [div_pow, lt_div_iff₀ (pow_pos hy k)] at hk
  exact (h k hpos).not_gt hk

/-- Arbitrarily long finite rows remove the bounded endpoint factor C.
All data for a single row may depend on its length. -/
theorem fixed_scale (hr : 0 ≤ r) (hC : 1 ≤ C) (hη : 0 < η)
    (hsmall : 0 < 1 - η * r) (h : ∀ k : ℕ, 1 ≤ k → RatioWindow r C η k) :
    (1 - exp (-η)) / η ≤ r ∧ r ≤ (exp η - 1) / η := by
  have hp := fun k hk => (h k hk).powers (zero_lt_one.trans_le hC) hsmall
  have hl : 1 - η * r ≤ exp (-η) :=
    remove_factor hC (exp_pos _) (fun k hk => (hp k hk).1)
  have hu : exp (-η) ≤ (1 + η * r)⁻¹ :=
    remove_factor hC (by positivity) (fun k hk => (hp k hk).2)
  rw [exp_neg, inv_le_inv₀ (exp_pos _) (by positivity)] at hu
  rw [div_le_iff₀ hη, le_div_iff₀ hη]
  constructor <;> linarith

private theorem exp_slope :
    Tendsto (fun t : ℝ => (exp t - 1) / t) (𝓝[>] 0) (𝓝 1) := by
  simpa only [smul_eq_mul, zero_add, exp_zero, div_eq_inv_mul] using
    (Real.hasDerivAt_exp 0).tendsto_slope_zero_right

private theorem neg_exp_slope :
    Tendsto (fun t : ℝ => (1 - exp (-t)) / t) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun t : ℝ => -exp (-t)) 1 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).neg.exp.neg
  convert hd.tendsto_slope_zero_right using 1
  funext t
  simp only [smul_eq_mul, zero_add, neg_zero, exp_zero]
  ring

/-- The normalized density r is one. Only the constant C has to work for
all rows and scales. No uniform rate of convergence in n is needed. -/
theorem identify (hr : 0 ≤ r) (hC : 1 ≤ C)
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k : ℕ, 1 ≤ k → RatioWindow r C η k) :
    r = 1 := by
  have hsmall : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < 1 - η * r := by
    have ht : Tendsto (fun η : ℝ => 1 - η * r) (𝓝[>] 0) (𝓝 (1 - 0 * r)) :=
      (show Continuous (fun η : ℝ => 1 - η * r) by fun_prop).continuousWithinAt
    exact ht.eventually_const_lt (by simp)
  have hs : ∀ᶠ η : ℝ in 𝓝[>] 0, (1 - exp (-η)) / η ≤ r ∧ r ≤ (exp η - 1) / η := by
    filter_upwards [h, hsmall, eventually_mem_nhdsWithin] with η hη hsm hpos
    exact fixed_scale hr hC hpos hsm hη
  exact le_antisymm (ge_of_tendsto exp_slope (hs.mono fun _ hx => hx.2))
    (le_of_tendsto neg_exp_slope (hs.mono fun _ hx => hx.1))

/-! ## From the two interval-mass inequalities -/

/-- Adjacent ratio at a common terminal generation. -/
def adjacent (w a : ℕ → ℝ) (i : ℕ) : ℝ :=
  exp (-(w (i + 1) - w i)) * (a (i + 1) / a i)

/-- Intermediate amplitudes cancel exactly, even when none of them
has a limit as the terminal generation increases. -/
theorem prod_adjacent (w a : ℕ → ℝ) (ha : ∀ i ≤ k, 0 < a i) :
    (∏ i ∈ range k, adjacent w a i) = exp (-(w k - w 0)) * (a k / a 0) := by
  induction k with
  | zero => simp [div_self (ha 0 le_rfl).ne']
  | succ k ih =>
    have hk := Nat.le_succ k
    rw [prod_range_succ, ih (fun i hi => ha i (hi.trans hk)), adjacent,
      mul_mul_mul_comm, ← Real.exp_add, mul_comm (a k / a 0),
      div_mul_div_cancel₀ (ha k hk).ne']
    rw [show -(w k - w 0) + -(w (k + 1) - w k) = -(w (k + 1) - w 0) by ring]

/-- Inputs at a Lebesgue point z in the notation of the supplement.
For each fixed (η,k), mass contains the interval probabilities multiplied
by L_z(n), and single denotes the single-success probabilities multiplied
by the same factor. The arrays w and a give terminal widths and amplitudes.
The two signed errors need only tend to zero for each individual interval. -/
def MassWindow (f A lo hi η : ℝ) (k : ℕ) : Prop :=
  ∃ mass single w a : ℕ → ℕ → ℝ,
    (∀ i ≤ k, Tendsto (fun n => single n i) atTop (𝓝 A)) ∧
    (∀ᶠ n in atTop, ∀ i ≤ k, lo ≤ a n i ∧ a n i ≤ hi) ∧
    ∀ i < k,
      Tendsto (fun n => w n (i + 1) - w n i) atTop (𝓝 η) ∧
      Tendsto (fun n => mass n i) atTop (𝓝 (η * f)) ∧
      ∃ e d : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) ∧
        ∀ᶠ n in atTop,
          single n i * (1 - adjacent (w n) (a n) i + e n) ≤ mass n i ∧
          mass n i ≤ single n (i + 1) * ((adjacent (w n) (a n) i)⁻¹ - 1 + d n)

variable {f A lo hi : ℝ}

/-- Convert the two mass bounds to bounds on the individual ratios.
The end-to-end exponential estimate uses only the common amplitude bounds. -/
theorem MassWindow.ratios (h : MassWindow f A lo hi η k) (hf : 0 ≤ f)
    (hA : 0 < A) (hlo : 0 < lo) (hhi : lo ≤ hi) (hη : 0 < η) :
    RatioWindow (f / A) (hi / lo) η k := by
  obtain ⟨mass, single, w, a, hs, ha, hrow⟩ := h
  refine ⟨fun n => adjacent (w n) (a n), fun n => w n k - w n 0, ?_, ?_, ?_⟩
  · have hsum := tendsto_finset_sum (f := fun i n => w n (i + 1) - w n i)
      (a := fun _ => η) (range k) (fun i hi => (hrow i (mem_range.mp hi)).1)
    simpa only [sum_range_sub, sum_const, card_range, nsmul_eq_mul] using hsum
  · filter_upwards [ha] with n hn
    have hap (i) (hi : i ≤ k) := hlo.trans_le (hn i hi).1
    have h0 := hn 0 (Nat.zero_le _)
    have hk := hn k le_rfl
    have hleft : lo / hi ≤ a n k / a n 0 :=
      div_le_div₀ (hap k le_rfl).le hk.1 (hap 0 (Nat.zero_le _)) h0.2
    have hright : a n k / a n 0 ≤ hi / lo :=
      div_le_div₀ (hlo.trans_le hhi).le hk.2 hlo h0.1
    rw [prod_adjacent _ _ hap, div_eq_mul_inv _ (hi / lo), inv_div, mul_comm (hi / lo)]
    exact ⟨mul_le_mul_of_nonneg_left hleft (exp_pos _).le,
      mul_le_mul_of_nonneg_left hright (exp_pos _).le⟩
  · intro i hik
    obtain ⟨_, hm, e, d, he, hd, hbr⟩ := hrow i hik
    have hs₀ := hs i hik.le
    have hs₁ := hs (i + 1) hik
    let v := fun n => 1 + mass n i / single n (i + 1) - d n
    have hv : Tendsto v atTop (𝓝 (1 + η * (f / A))) := by
      simpa only [v, Pi.div_apply, mul_div_assoc, sub_zero] using
        (((hm.div hs₁ hA.ne').const_add 1).sub hd)
    have hv0 : 0 < 1 + η * (f / A) := by positivity
    refine ⟨fun n => 1 + e n - mass n i / single n i, fun n => (v n)⁻¹, ?_,
      hv.inv₀ hv0.ne', ?_⟩
    · simpa only [Pi.div_apply, mul_div_assoc, add_zero] using
        ((he.const_add 1).sub (hm.div hs₀ hA.ne'))
    · filter_upwards [ha, hbr, hs₀.eventually_const_lt hA, hs₁.eventually_const_lt hA,
        hv.eventually_const_lt hv0] with n hn hb h₀ h₁ hvn
      have hr : 0 < adjacent (w n) (a n) i :=
        mul_pos (exp_pos _) (div_pos (hlo.trans_le (hn _ hik).1) (hlo.trans_le (hn _ hik.le).1))
      have hleft := (le_div_iff₀' h₀).mpr hb.1
      have hright := (div_le_iff₀' h₁).mpr hb.2
      constructor
      · linarith
      · apply (le_inv_comm₀ hr hvn).mpr
        unfold v
        linarith

/-- Section 8, starting directly from the scaled interval-mass brackets
and the three pointwise limits, with common amplitude bounds. -/
theorem identify_from_masses (hf : 0 ≤ f) (hA : 0 < A) (hlo : 0 < lo)
    (hhi : lo ≤ hi)
    (h : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ k : ℕ, 1 ≤ k → MassWindow f A lo hi η k) :
    f = A := by
  apply (div_eq_one_iff_eq hA.ne').mp
  apply identify (div_nonneg hf hA.le) ((one_le_div hlo).mpr hhi)
  filter_upwards [h, eventually_mem_nhdsWithin] with η hrow hη
  exact fun k hk => (hrow k hk).ratios hf hA hlo hhi hη

end BarrierPhase.Density
