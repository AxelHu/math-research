import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Weighted finite incidence comparison

The entries of a joint distribution form a finite type `E` of *positive*
masses. Each projection has nonempty fibers of size at most `K`. This
convention also computes the correct support size at order zero.

We use natural logarithms. All weights in the partition functions are
multiplicative, so the application in the paper takes `T = 2^(B * ‖s‖)`.
-/

noncomputable section

open Finset

namespace BoundedIncidence

variable {E A X Y : Type*}

/-- The unnormalized tilted partition sum. -/
def partition [Fintype A] (q : ℝ) (w t : A → ℝ) : ℝ :=
  ∑ i, w i ^ q * t i

/-- Exact mass of one projection fiber. -/
def mass [Fintype E] [DecidableEq A] (p : E → A) (μ : E → ℝ) (i : A) : ℝ :=
  ∑ e with p e = i, μ e

/-- Positive entries incident to a label, with a common bound on their count. -/
structure Bounded [Fintype E] [DecidableEq A] (p : E → A) (K : ℝ) : Prop where
  onto : Function.Surjective p
  card : ∀ i, ((univ.filter fun e => p e = i).card : ℝ) ≤ K

private lemma shifted_power {x : ℝ} (hx : 0 < x) (q : ℝ) :
    x * x ^ (q - 1) = x ^ q := by
  rw [Real.rpow_sub_one hx.ne', mul_div_cancel₀ _ hx.ne']

private lemma average_power {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (q : ℝ) :
    n * (n⁻¹ * t) ^ q = n ^ (1 - q) * t ^ q := by
  rw [Real.mul_rpow (inv_nonneg.mpr hn.le) ht, Real.inv_rpow hn.le,
    Real.rpow_sub hn, Real.rpow_one, div_eq_mul_inv, mul_assoc]

/-- Splitting a positive mass into at most `K` parts puts its correction in
the same interval for every row and every column, including `q = 0`. -/
theorem fiber_bounds (s : Finset E) (hs : s.Nonempty) (μ : E → ℝ)
    (hμ : ∀ e, 0 < μ e) {K q : ℝ} (hsK : (s.card : ℝ) ≤ K) (hq : 0 ≤ q) :
    K ^ min 0 (1 - q) * (∑ e ∈ s, μ e) ^ q ≤ ∑ e ∈ s, μ e ^ q ∧
    ∑ e ∈ s, μ e ^ q ≤ K ^ max 0 (1 - q) * (∑ e ∈ s, μ e) ^ q := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  have ht : 0 < ∑ e ∈ s, μ e := sum_pos (fun e _ => hμ e) hs
  have hle (e) (he : e ∈ s) : μ e ≤ ∑ i ∈ s, μ i :=
    single_le_sum (fun i _ => (hμ i).le) he
  have hsum : (∑ _e ∈ s, (s.card : ℝ)⁻¹) = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']
  have hweights (_e : E) (_he : _e ∈ s) := (inv_pos.mpr hn).le
  have hmem (e : E) (_he : e ∈ s) : μ e ∈ Set.Ici (0 : ℝ) := (hμ e).le
  rcases le_total q 1 with h | h
  · rw [min_eq_left (by linarith : 0 ≤ 1 - q), max_eq_right (by linarith : 0 ≤ 1 - q),
      Real.rpow_zero, one_mul]
    constructor
    · rw [← shifted_power ht q, sum_mul]
      refine sum_le_sum fun e he => ?_
      have hp := Real.rpow_le_rpow_of_nonpos (hμ e) (hle e he) (by linarith : q - 1 ≤ 0)
      exact (mul_le_mul_of_nonneg_left hp (hμ e).le).trans_eq (shifted_power (hμ e) q)
    · have hj := (Real.concaveOn_rpow hq h).le_map_sum hweights hsum hmem
      simp only [smul_eq_mul, ← mul_sum] at hj
      have hj' := mul_le_mul_of_nonneg_left hj hn.le
      rw [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, average_power hn ht.le] at hj'
      exact hj'.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hn.le hsK (by linarith)) (Real.rpow_nonneg ht.le _))
  · rw [min_eq_right (by linarith : 1 - q ≤ 0), max_eq_left (by linarith : 1 - q ≤ 0),
      Real.rpow_zero, one_mul]
    constructor
    · have hj := (convexOn_rpow h).map_sum_le hweights hsum hmem
      simp only [smul_eq_mul, ← mul_sum] at hj
      have hj' := mul_le_mul_of_nonneg_left hj hn.le
      rw [average_power hn ht.le, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul] at hj'
      exact (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hn hsK (by linarith : 1 - q ≤ 0))
        (Real.rpow_nonneg ht.le _)).trans hj'
    · rw [← shifted_power ht q, sum_mul]
      refine sum_le_sum fun e he => ?_
      have hp := Real.rpow_le_rpow (hμ e).le (hle e he) (by linarith : 0 ≤ q - 1)
      exact (shifted_power (hμ e) q).symm.trans_le (mul_le_mul_of_nonneg_left hp (hμ e).le)


variable [Fintype E] [Fintype A]

private lemma pos_partition [Nonempty A] {w t : A → ℝ}
    (hw : ∀ i, 0 < w i) (ht : ∀ i, 0 < t i) (q : ℝ) :
    0 < partition q w t :=
  sum_pos (fun i _ => mul_pos (Real.rpow_pos_of_pos (hw i) q) (ht i)) univ_nonempty

private lemma tilt_change {μ t u : E → ℝ} {T : ℝ} (q : ℝ)
    (hμ : ∀ e, 0 < μ e) (htu : ∀ e, t e ≤ T * u e) :
    partition q μ t ≤ T * partition q μ u := by
  unfold partition
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  rw [mul_left_comm T]
  exact mul_le_mul_of_nonneg_left (htu e) (Real.rpow_nonneg (hμ e).le _)

private lemma mass_change {w v t : A → ℝ} {C q : ℝ} (hC : 0 < C) (hq : 0 ≤ q)
    (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i) (ht : ∀ i, 0 < t i)
    (hwv : ∀ i, w i ≤ C * v i) :
    partition q w t ≤ C ^ q * partition q v t := by
  unfold partition
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← Real.mul_rpow hC.le (hv i).le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hw i).le (hwv i) hq) (ht i).le

variable [DecidableEq A]

omit [Fintype A] in
lemma Bounded.fiber_nonempty {p : E → A} {K : ℝ} (hp : Bounded p K) (i : A) :
    (univ.filter fun e => p e = i).Nonempty := by
  obtain ⟨e, he⟩ := hp.onto i
  exact ⟨e, mem_filter.mpr ⟨mem_univ _, he⟩⟩

omit [Fintype A] in
lemma Bounded.mass_pos {p : E → A} {μ : E → ℝ} {K : ℝ} (hp : Bounded p K)
    (hμ : ∀ e, 0 < μ e) (i : A) : 0 < mass p μ i :=
  sum_pos (fun e _ => hμ e) (hp.fiber_nonempty i)

private lemma split_weight {p : E → A} {μ : E → ℝ} {t : A → ℝ} {K q : ℝ}
    (hp : Bounded p K) (hμ : ∀ e, 0 < μ e) (ht : ∀ i, 0 < t i) (hq : 0 ≤ q) :
    K ^ min 0 (1 - q) * partition q (mass p μ) t ≤ partition q μ (t ∘ p) ∧
    partition q μ (t ∘ p) ≤ K ^ max 0 (1 - q) * partition q (mass p μ) t := by
  have fiber (i : A) :
      ∑ e with p e = i, μ e ^ q * (t ∘ p) e =
      (∑ e with p e = i, μ e ^ q) * t i := by
    rw [sum_mul]
    refine sum_congr rfl fun e he => ?_
    rw [Function.comp_apply, (mem_filter.mp he).2]
  have equation : partition q μ (t ∘ p) = ∑ i, (∑ e with p e = i, μ e ^ q) * t i := by
    exact (sum_fiberwise univ p (fun e => μ e ^ q * (t ∘ p) e)).symm.trans
      (sum_congr rfl fun i _ => fiber i)
  have h (i : A) := fiber_bounds _ (hp.fiber_nonempty i) μ hμ (hp.card i) hq
  rw [equation]
  unfold partition
  rw [mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i).1 (ht i).le
  · refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i).2 (ht i).le

private lemma split_log [Nonempty A] {p : E → A} {μ : E → ℝ} {t : A → ℝ} {K q : ℝ}
    (hp : Bounded p K) (hμ : ∀ e, 0 < μ e) (ht : ∀ i, 0 < t i)
    (hK : 0 < K) (hq : 0 ≤ q) :
    min 0 (1 - q) * Real.log K + Real.log (partition q (mass p μ) t)
        ≤ Real.log (partition q μ (t ∘ p)) ∧
    Real.log (partition q μ (t ∘ p))
        ≤ max 0 (1 - q) * Real.log K + Real.log (partition q (mass p μ) t) := by
  obtain ⟨h₁, h₂⟩ := split_weight hp hμ ht hq
  have hz := pos_partition (hp.mass_pos hμ) ht q
  have hp₁ := mul_pos (Real.rpow_pos_of_pos hK (min 0 (1 - q))) hz
  have h₃ := Real.log_le_log hp₁ h₁
  have h₄ := Real.log_le_log (hp₁.trans_le h₁) h₂
  rw [Real.log_mul (Real.rpow_pos_of_pos hK _).ne' hz.ne', Real.log_rpow hK] at h₃ h₄
  exact ⟨h₃, h₄⟩


variable [Fintype X] [Fintype Y]

private lemma product_partition (q : ℝ) {w u : X → ℝ} {v t : Y → ℝ}
    (hw : ∀ x, 0 < w x) (hv : ∀ y, 0 < v y) :
    partition q (fun a : X × Y => w a.1 * v a.2) (fun a => u a.1 * t a.2)
      = partition q w u * partition q v t := by
  unfold partition
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Real.mul_rpow (hw x).le (hv y).le]
  ring

private lemma width (q : ℝ) : max 0 (1 - q) - min 0 (1 - q) = |1 - q| := by
  rcases le_total 0 (1 - q) with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonneg h, sub_zero]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonpos h, zero_sub]

variable [DecidableEq X] [DecidableEq Y]

/-- One cut, with row marginal comparable to a product and incident weights
comparable within a factor `T`. The target mass is the actual column marginal.
The two splitting corrections cost only one copy of `|1 - q| * log K`.
Normalization of the three input mass functions is unnecessary. -/
theorem cut_defect [Nonempty E] (row : E → X × Y) (col : E → A)
    (μ : E → ℝ) (w u : X → ℝ) (v t : Y → ℝ) (s : A → ℝ)
    {K C T q : ℝ} (hK : 0 < K) (hC : 0 < C) (hT : 0 < T) (hq : 0 ≤ q)
    (hr : Bounded row K) (hc : Bounded col K)
    (hμ : ∀ e, 0 < μ e) (hw : ∀ x, 0 < w x) (hv : ∀ y, 0 < v y)
    (hu : ∀ x, 0 < u x) (ht : ∀ y, 0 < t y) (hs : ∀ a, 0 < s a)
    (hr₁ : ∀ a : X × Y, mass row μ a ≤ C * (w a.1 * v a.2))
    (hr₂ : ∀ a : X × Y, w a.1 * v a.2 ≤ C * mass row μ a)
    (ht₁ : ∀ e, s (col e) ≤ T * (u (row e).1 * t (row e).2))
    (ht₂ : ∀ e, u (row e).1 * t (row e).2 ≤ T * s (col e)) :
    |Real.log (partition q (mass col μ) s) - Real.log (partition q w u)
      - Real.log (partition q v t)| ≤ |1 - q| * Real.log K + q * Real.log C + Real.log T := by
  let e₀ : E := Classical.arbitrary E
  letI : Nonempty X := ⟨(row e₀).1⟩
  letI : Nonempty Y := ⟨(row e₀).2⟩
  letI : Nonempty A := ⟨col e₀⟩
  let r : X × Y → ℝ := fun a => w a.1 * v a.2
  let b : X × Y → ℝ := fun a => u a.1 * t a.2
  have hrp (a) : 0 < r a := mul_pos (hw _) (hv _)
  have hbp (a) : 0 < b a := mul_pos (hu _) (ht _)
  obtain ⟨hrL, hrU⟩ := split_log hr hμ hbp hK hq
  obtain ⟨hcL, hcU⟩ := split_log hc hμ hs hK hq
  have hrm := hr.mass_pos hμ
  have hmr := pos_partition hrm hbp q
  have hpr := pos_partition hrp hbp q
  have h₁ := Real.log_le_log hmr (mass_change hC hq hrm hrp hbp hr₁)
  have h₂ := Real.log_le_log hpr (mass_change hC hq hrp hrm hbp hr₂)
  rw [Real.log_mul (Real.rpow_pos_of_pos hC _).ne' hpr.ne', Real.log_rpow hC] at h₁
  rw [Real.log_mul (Real.rpow_pos_of_pos hC _).ne' hmr.ne', Real.log_rpow hC] at h₂
  have hz₁ : 0 < partition q μ (s ∘ col) :=
    pos_partition hμ (fun e => hs (col e)) q
  have hz₂ : 0 < partition q μ (b ∘ row) :=
    pos_partition hμ (fun e => hbp (row e)) q
  have h₃ := Real.log_le_log hz₁ (tilt_change (u := b ∘ row) q hμ ht₁)
  have h₄ := Real.log_le_log hz₂ (tilt_change (u := s ∘ col) q hμ ht₂)
  rw [Real.log_mul hT.ne' hz₂.ne'] at h₃
  rw [Real.log_mul hT.ne' hz₁.ne'] at h₄
  have heq : Real.log (partition q r b) =
      Real.log (partition q w u) + Real.log (partition q v t) := by
    dsimp [r, b]
    rw [product_partition q hw hv,
      Real.log_mul (pos_partition hw hu q).ne' (pos_partition hv ht q).ne']
  rw [← width q]
  apply abs_le.mpr
  constructor
  · linarith only [hrL, hcU, h₂, h₄, heq]
  · linarith only [hcL, hrU, h₁, h₃, heq]

end BoundedIncidence
