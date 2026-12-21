import Mathlib

/-!
Lower estimate for Preprint 216. The grid uses a common alphabet, including
when the logarithmic height budget has a nonzero remainder. The row bounds
below use the assignment root itself, so the additive estimate for the
mixture may have either sign.
-/

noncomputable section
open Finset Filter
open scoped Topology

namespace TruncatedEntropy.Lower

/-- The two arms of the ruler in Section 3, before exponentiating. -/
def marks (d : ℕ) : Finset ℕ :=
  range d ∪ (range d).image (fun k => (k + 1) * d)

theorem marks_card (d : ℕ) : (marks d).card ≤ 2 * d := by
  unfold marks
  refine (card_union_le _ _).trans ?_
  rw [two_mul, card_range]
  exact Nat.add_le_add_left (card_image_le.trans (card_range d).le) _

theorem marks_difference {d j : ℕ} (h : 1 ≤ j) (hmax : j ≤ d ^ 2) :
    ∃ b ∈ marks d, ∃ a ∈ marks d, b = j + a := by
  have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hmax; omega)
  let k := (j - 1) / d
  let r := (j - 1) % d
  have hk : k < d := (Nat.div_lt_iff_lt_mul hd).2 (by rw [← pow_two]; omega)
  have hr : r < d := Nat.mod_lt _ hd
  have hkr : r + d * k = j - 1 := Nat.mod_add_div _ _
  refine ⟨(k + 1) * d, mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hk)),
    d - 1 - r, mem_union_left _ (mem_range.mpr (by omega)), ?_⟩
  rw [add_mul, one_mul, Nat.mul_comm k d]
  omega

def cutoff (m : ℕ) : ℕ := (m / 2) ^ 2 / 2

/-- The witness is a single alphabet, selected before the row and the gap. -/
theorem common_alphabet (m : ℕ) (hm : 1 ≤ m) :
    ∃ S : Finset ℕ, S.card ≤ m ∧ 0 ∈ S ∧
      ∀ j, 1 ≤ j → j ≤ 2 * cutoff m → ∃ b ∈ S, ∃ a ∈ S, b = j + a := by
  by_cases h : m / 2 = 0
  · refine ⟨{0}, by simpa using hm, by simp, ?_⟩
    intro j hj hj'
    simp [cutoff, h] at hj'
    omega
  refine ⟨marks (m / 2), (marks_card _).trans (Nat.mul_div_le m 2),
    mem_union_left _ (mem_range.mpr (Nat.pos_of_ne_zero h)), ?_⟩
  exact fun _ hj hj' => marks_difference hj (hj'.trans (Nat.mul_div_le _ _))

/-- A single scaling preserves each weighted power, including zero tests. -/
theorem encode_pair {d j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ d ^ 2)
    {β : ℝ} :
    ∃ b ∈ marks d, ∃ a ∈ marks d,
      Real.exp (b : ℝ) * Real.exp (-(j : ℝ)) = Real.exp (a : ℝ) ∧
      ∀ x : ℝ, 0 ≤ x →
        Real.exp (-β * b) * (Real.exp b * x) ^ β = x ^ β := by
  obtain ⟨b, hb, a, ha, h⟩ := marks_difference hj hj'
  refine ⟨b, hb, a, ha, ?_, ?_⟩
  · rw [← Real.exp_add, h, Nat.cast_add]
    ring_nf
  · intro x hx
    rw [Real.mul_rpow (Real.exp_pos _).le hx, ← Real.exp_mul, ← mul_assoc,
      ← Real.exp_add, show -β * (b : ℝ) + b * β = 0 by ring, Real.exp_zero, one_mul]

theorem cutoff_lower {m : ℕ} (hm : 4 ≤ m) :
    m ^ 2 ≤ 16 * cutoff m := by
  let d := m / 2
  change m ^ 2 ≤ 16 * (d ^ 2 / 2)
  have h : m ≤ 2 * d + 1 := by unfold d; omega
  have hd : 2 ≤ d := by unfold d; omega
  rcases hd.eq_or_lt with hd | hd
  · rw [← hd] at h ⊢
    have : m ^ 2 ≤ 5 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have ht : (2 * d + 1) ^ 2 + 8 ≤ 8 * d ^ 2 := by
    nlinarith [Nat.zero_le ((d - 3) ^ 2)]
  have hm' := Nat.pow_le_pow_left h 2
  omega

/-- A_r is the weighted average of the individual truncated log weights. -/
def budget {ι : Type*} [Fintype ι] (w l : ι → ℝ) (r : ℝ) : ℝ :=
  ∑ i, w i * min (l i) r

theorem budget_compare {ι : Type*} [Fintype ι] {w l : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hl : ∀ i, 0 ≤ l i)
    (m : ℕ) :
    1 + budget w l ((m : ℝ) ^ 2) ≤ 16 * (1 + budget w l (cutoff m)) := by
  have point (i : ι) :
      1 + min (l i) ((m : ℝ) ^ 2) ≤ 16 * (1 + min (l i) (cutoff m : ℝ)) := by
    by_cases h : l i ≤ (cutoff m : ℝ)
    · rw [min_eq_left h]
      linarith [hl i, min_le_left (l i) ((m : ℝ) ^ 2)]
    rw [min_eq_right (le_of_not_ge h)]
    have ht : (m : ℝ) ^ 2 ≤ 15 + 16 * (cutoff m : ℝ) := by
      by_cases hm : 4 ≤ m
      · have hh : (m : ℝ) ^ 2 ≤ 16 * (cutoff m : ℝ) := by exact_mod_cast cutoff_lower hm
        linarith
      have hh : (m : ℝ) ≤ 3 := by exact_mod_cast (show m ≤ 3 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) (cutoff m)]
    linarith [min_le_right (l i) ((m : ℝ) ^ 2)]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (point i) (hw i)
  simp_rw [show ∀ a b : ℝ, a * (16 * (1 + b)) = 16 * (a + a * b) by intros; ring,
    mul_add, mul_one] at h
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs, ← mul_add] at h
  exact h

/-- The second-order lower tangent in Lemma 4.1 also holds at zero.
Use the upper Bernoulli inequality at the complementary exponent, and
multiply the square of the gap from one by the nonnegative power. -/
theorem unit_tangent {x u : ℝ} (hx : 0 ≤ x) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    1 + (1 - u) * (x - 1) - u * (x - 1) ^ 2 ≤ x ^ (1 - u) := by
  have ha := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hu hu'
  rw [show 1 + (x - 1) = x by ring] at ha
  have hb : x ^ (1 - u) * x ^ u = x := by
    rw [← Real.rpow_add' hx (by linarith : 1 - u + u ≠ 0), sub_add_cancel, Real.rpow_one]
  have hc := mul_nonneg (Real.rpow_nonneg hx (1 - u)) (sq_nonneg (x ^ u - 1))
  have hd := mul_le_mul_of_nonneg_left ha hx
  nlinarith only [hc, hd, hb, congrArg (fun z : ℝ => z * x ^ u) hb]

theorem tangent {x y u : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    y ^ (1 - u) + (1 - u) * y ^ (1 - u - 1) * (x - y)
      - u * y ^ (1 - u - 2) * (x - y) ^ 2 ≤ x ^ (1 - u) := by
  have h := unit_tangent (div_nonneg hx hy.le) hu hu'
  rw [Real.div_rpow hx hy.le] at h
  have h' := (le_div_iff₀ (by positivity : 0 < y ^ (1 - u))).mp h
  rw [Real.rpow_sub hy (1 - u) 1, Real.rpow_sub hy (1 - u) 2, Real.rpow_one, Real.rpow_two]
  refine le_trans (le_of_eq ?_) h'
  field_simp

/-- The two losses that enter after conditioning on the common lower height. -/
theorem mean_defect {u y δ v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hy : 1 ≤ y)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hv : 0 ≤ v) :
    (1 - u) * y ^ (1 - u - 1) * δ + u * y ^ (1 - u - 2) * (v + δ ^ 2)
      ≤ δ + u * v := by
  have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hy (show 1 - u - 1 ≤ 0 by linarith)
  have h₂ := Real.rpow_le_one_of_one_le_of_nonpos hy (show 1 - u - 2 ≤ 0 by linarith)
  calc
    _ ≤ (1 - u) * 1 * δ + u * 1 * (v + δ ^ 2) := by
      have : 0 ≤ 1 - u := sub_nonneg.mpr hu'
      gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hu (show 0 ≤ δ - δ ^ 2 by nlinarith)]

/-- A finite conditional law, with W fixed. We use the variance about the
actual mean, without assuming that the omitted part has zero mean. -/
theorem conditional_row {ι : Type*} [Fintype ι] {P X : ι → ℝ}
    (hP : ∀ i, 0 ≤ P i) (hs : ∑ i, P i = 1) (hx : ∀ i, 0 ≤ X i)
    {u W δ v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (hW : 0 ≤ W)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hv : 0 ≤ v)
    (hmean : ∑ i, P i * X i = 1 + W - δ)
    (hvar : ∑ i, P i * (X i - (1 + W - δ)) ^ 2 ≤ v) :
    1 + (1 - u) * W - u * W ^ 2 - δ - u * v ≤
      ∑ i, P i * X i ^ (1 - u) := by
  let y := 1 + W
  have hy : 1 ≤ y := by unfold y; linarith
  have hy' : 0 < y := by linarith
  let c := (1 - u) * y ^ (1 - u - 1)
  let e := u * y ^ (1 - u - 2)
  have he : 0 ≤ e := by unfold e; positivity
  have hd : ∑ i, P i * (X i - y) = -δ := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hs, hmean]
    unfold y
    ring
  have hv' : ∑ i, P i * (X i - y) ^ 2 ≤ v + δ ^ 2 := by
    have hsq : ∑ i, P i * (X i - (1 + W - δ)) ^ 2 =
        ∑ i, P i * (X i - y) ^ 2 + 2 * δ * (∑ i, P i * (X i - y)) +
        (∑ i, P i) * δ ^ 2 := by
      rw [mul_sum, sum_mul, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold y
      ring
    rw [hsq, hd, hs] at hvar
    linarith
  have hlin : y ^ (1 - u) - c * δ - e * (v + δ ^ 2)
      ≤ ∑ i, P i * X i ^ (1 - u) := by
    calc
      _ ≤ y ^ (1 - u) - c * δ - e * (∑ i, P i * (X i - y) ^ 2) := by gcongr
      _ = ∑ i, P i * (y ^ (1 - u) + c * (X i - y) - e * (X i - y) ^ 2) := by
        conv_lhs =>
          rw [sub_eq_add_neg _ (c * δ), ← mul_neg, ← hd, ← one_mul (y ^ (1 - u)), ← hs]
        rw [sum_mul, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, hs]
        refine sum_congr rfl fun i _ => ?_
        ring
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (tangent (hx i) hy' hu hu') (hP i)
  have ht := unit_tangent hy'.le hu hu'
  rw [show y - 1 = W by unfold y; ring] at ht
  have hm : c * δ + e * (v + δ ^ 2) ≤ δ + u * v :=
    mean_defect hu hu' hy hδ hδ' hv
  linarith only [hm, ht, hlin]

/-- The common gain pays for the leading coordinate if a z H ≥ 1.
Otherwise its cost fits directly in the additive error. -/
theorem leader_payment {u H z a c : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hH : 0 < H) (hz : 0 < z)
    (ha : 0 < a) (hc : c * a ^ (-u) = 2 / u) :
    z ^ (1 - u) / u ≤
      c * H ^ u * z * min 1 ((a * z * H) ^ (-u)) + a ^ (-(1 - u)) / u * H ^ (-(1 - u)) := by
  have hcp : 0 ≤ c := by
    by_contra! h
    have : c * a ^ (-u) < 0 := mul_neg_of_neg_of_pos h (by positivity)
    rw [hc] at this
    exact (by positivity : 0 < 2 / u).not_ge this.le
  rcases le_total 1 (a * z * H) with h | h
  · rw [min_eq_right (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr hu.le))]
    have hpay : c * H ^ u * z * (a * z * H) ^ (-u) = 2 / u * z ^ (1 - u) := by
      rw [Real.mul_rpow (by positivity : 0 ≤ a * z) hH.le,
        Real.mul_rpow ha.le hz.le, Real.rpow_sub hz, Real.rpow_one,
        Real.rpow_neg hH.le, Real.rpow_neg hz.le, ← hc]
      field_simp
    rw [hpay]
    have : 0 ≤ z ^ (1 - u) / u := by positivity
    linarith [show 0 ≤ a ^ (-(1 - u)) / u * H ^ (-(1 - u)) by positivity,
      show 2 / u * z ^ (1 - u) = 2 * (z ^ (1 - u) / u) by ring]
  · have hbound : z ≤ (a * H)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by positivity : 0 < a * H)]
      linarith
    have hpow := Real.rpow_le_rpow hz.le hbound (sub_nonneg.mpr hu')
    rw [Real.inv_rpow (by positivity : 0 ≤ a * H),
      ← Real.rpow_neg (by positivity : 0 ≤ a * H), Real.mul_rpow ha.le hH.le] at hpow
    have h0 : 0 ≤ c * H ^ u * z * min 1 ((a * z * H) ^ (-u)) := by positivity
    refine le_add_of_nonneg_of_le h0 ?_
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hpow hu.le

/-- Section 6. The two inputs are the mixture estimate and the bound for
the assignment root, with the latter error written as G times C. -/
theorem compare_roots {H G R J β p C E A B : ℝ}
    (hH : 0 < H) (hG : 0 < G) (hR : 0 < R) (hJ : 0 ≤ J)
    (hp : 1 ≤ p) (hβ : β * p = 1)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hB : 0 < B) (hBH : B ≤ 1 + H) (hAB : 1 + A ≤ 16 * B)
    (hmixture : H + β * Real.log B - E ≤ J)
    (hassign : R ≤ G * H ^ (1 - β) + G * C * H ^ (-β)) :
    H + Real.log (1 + A) - (p * (E + C) + C + Real.log 16)
      ≤ G ^ p * (J / R) ^ p := by
  have hp0 : 0 ≤ p := by linarith
  have hden : 0 < H + C := by positivity
  have hscale : H ^ β * R ≤ G * (H + C) := by
    refine (mul_le_mul_of_nonneg_left hassign (by positivity : 0 ≤ H ^ β)).trans_eq ?_
    rw [Real.rpow_sub hH, Real.rpow_one, Real.rpow_neg hH.le]
    field_simp
  have hratio : H ^ β * (J / (H + C)) ≤ G * (J / R) := by
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hden hR]
    nlinarith only [mul_le_mul_of_nonneg_right hscale hJ]
  have hpow := Real.rpow_le_rpow (by positivity) hratio hp0
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hH.le,
    hβ, Real.rpow_one, Real.mul_rpow hG.le (by positivity)] at hpow
  have hsave : Real.log B - p * (E + C) ≤ p * (J - (H + C)) := by
    have hr := mul_le_mul_of_nonneg_left hmixture hp0
    nlinarith only [hr, congrArg (fun z : ℝ => z * Real.log B) hβ]
  have hl : Real.log B ≤ H := by linarith [Real.log_le_sub_one_of_pos hB]
  have hbudget := Real.log_le_log (by positivity : 0 < 1 + A) hAB
  rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hB.ne'] at hbudget
  have hr := one_add_mul_self_le_rpow_one_add
    (s := J / (H + C) - 1) (by linarith [div_nonneg hJ hden.le]) hp
  rw [show 1 + (J / (H + C) - 1) = J / (H + C) by ring] at hr
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hr hH.le).trans hpow)
  calc
    _ ≤ H + Real.log B - p * (E + C) - C := by linarith
    _ ≤ H * (1 + p * (J / (H + C) - 1)) := by
      apply (mul_le_mul_iff_right₀ hden).mp
      rw [show (H + C) * (H * (1 + p * (J / (H + C) - 1))) =
        H * (H + C) + H * (p * (J - (H + C))) by field_simp]
      have loss := mul_le_mul_of_nonneg_left
        (show Real.log B ≤ H + p * (E + C) + C by
          linarith [show 0 ≤ p * (E + C) by positivity]) hC
      nlinarith only [loss, mul_le_mul_of_nonneg_left hsave hH.le]

private theorem min_shift (x c r : ℝ) :
    |min (x + c) r - min x r| ≤ |c| := by
  have l := neg_abs_le c
  have h := le_abs_self c
  have a := abs_nonneg c
  rw [abs_le]
  rcases le_total (x + c) r with h₁ | h₁ <;> rcases le_total x r with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂]
    constructor <;> linarith
  · rw [min_eq_left h₁, min_eq_right h₂]
    constructor <;> linarith
  · rw [min_eq_right h₁, min_eq_left h₂]
    constructor <;> linarith
  · rw [min_eq_right h₁, min_eq_right h₂]
    constructor <;> linarith

/-- The common normalization shift may move some summands across
the truncation threshold. Its total cost is at most s |log s|. -/
theorem truncated_shift {w l : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (n : ℕ) (r c : ℝ) :
    |(∑ i ∈ range n, w i * min (l i + c) r) - ∑ i ∈ range n, w i * min (l i) r|
      ≤ (∑ i ∈ range n, w i) * |c| := by
  rw [← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (min_shift _ _ _) (hw i)

/-- Prefix passage for finite entropy. The two expressions on the left
are the entropy and budget of a normalized prefix, both multiplied by its mass. -/
theorem prefix_limits {w l : ℕ → ℝ} {r H A : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : HasSum w 1) (hH : HasSum (fun i => w i * l i) H)
    (hA : HasSum (fun i => w i * min (l i) r) A) :
    let s := fun n => ∑ i ∈ range n, w i
    Tendsto (fun n => (∑ i ∈ range n, w i * l i) + s n * Real.log (s n)) atTop (𝓝 H) ∧
    Tendsto (fun n => ∑ i ∈ range n, w i * min (l i + Real.log (s n)) r)
      atTop (𝓝 A) := by
  intro s
  have hs' : Tendsto s atTop (𝓝 1) := hs.tendsto_sum_nat
  have hl : Tendsto (fun n => Real.log (s n)) atTop (𝓝 0) := by
    simpa using hs'.log one_ne_zero
  constructor
  · simpa using hH.tendsto_sum_nat.add (hs'.mul hl)
  let diff := fun n => (∑ i ∈ range n, w i * min (l i + Real.log (s n)) r)
    - ∑ i ∈ range n, w i * min (l i) r
  have hdiff : Tendsto diff atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => s n * |Real.log (s n)|) ?_ ?_
    · intro n
      rw [Real.norm_eq_abs]
      exact truncated_shift (l := l) hw n r _
    · simpa using hs'.mul hl.abs
  simpa [diff] using hdiff.add hA.tendsto_sum_nat

/-- Apply the root comparison at the actual alphabet cutoff. Only the two
model estimates need to be supplied. The loss is uniform in the number
of labels, their masses, and the height budget. -/
theorem finite_lower {ι : Type*} [Fintype ι] {w l : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (hl : ∀ i, 0 ≤ l i)
    (m : ℕ) {H G R J β p C E : ℝ} (hentropy : ∑ i, w i * l i = H)
    (hH : 0 < H) (hG : 0 < G) (hR : 0 < R) (hJ : 0 ≤ J)
    (hp : 1 ≤ p) (hβ : β * p = 1) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hmixture : H + β * Real.log (1 + budget w l (cutoff m)) - E ≤ J)
    (hassign : R ≤ G * H ^ (1 - β) + G * C * H ^ (-β)) :
    H + Real.log (1 + budget w l ((m : ℝ) ^ 2)) - (p * (E + C) + C + Real.log 16)
      ≤ G ^ p * (J / R) ^ p := by
  have nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ budget w l r :=
    sum_nonneg fun i _ => mul_nonneg (hw i) (le_min (hl i) hr)
  have hcap : budget w l (cutoff m) ≤ H := by
    rw [← hentropy]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hw i)
  exact compare_roots hH hG hR hJ hp hβ hC hE (nonneg _ (sq_nonneg _))
    (add_pos_of_pos_of_nonneg zero_lt_one (nonneg _ (Nat.cast_nonneg _)))
    (add_le_add_right hcap 1) (budget_compare hw hs hl m) hmixture hassign

end TruncatedEntropy.Lower
