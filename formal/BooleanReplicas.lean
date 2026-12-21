import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

/-!
# The sum and the largest observation

Section 2 of Preprint 203. On an arbitrary finite product law the
one-variable truncated moment controls the expected excess of the
sum over the maximum. The coordinates may have different laws and
different scores. No atomlessness or uniqueness of a maximizer is used.
-/

noncomputable section
open Finset

namespace BooleanReplicas

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

def weight (p : ι → Ω → ℝ) (x : ι → Ω) : ℝ := ∏ j, p j (x j)

private def replaceOne (i : ι) (z : (ι → Ω) × Ω) : (ι → Ω) × Ω :=
  (Function.update z.1 i z.2, z.1 i)

omit [Fintype ι] in
private theorem replace_twice (i : ι) :
    Function.Involutive (replaceOne (Ω := Ω) i) := by
  rintro ⟨x, a⟩
  simp [replaceOne]

private theorem swap_weight (p : ι → Ω → ℝ) (x : ι → Ω) (i : ι) (a : Ω) :
    weight p (Function.update x i a) * p i (x i) = weight p x * p i a := by
  have h : ∏ j ∈ univ.erase i, p j (Function.update x i a j) =
      ∏ j ∈ univ.erase i, p j (x j) := by
    apply prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  unfold weight
  rw [← mul_prod_erase univ (fun j => p j (Function.update x i a j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => p j (x j)) (mem_univ i), Function.update_self, h]
  ring

variable [Fintype Ω]

theorem normalized {p : ι → Ω → ℝ} (hp : ∀ i, ∑ a, p i a = 1) :
    ∑ x, weight p x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum p]
  simp [hp]

/-- Exchanging one coordinate with an independent draw of that marginal
preserves expectation. This gives the conditioning step without any
positive-mass assumption on individual atoms. -/
theorem resample {p : ι → Ω → ℝ} (hp : ∀ i, ∑ a, p i a = 1) (i : ι)
    (g : (ι → Ω) → ℝ) :
    ∑ x, weight p x * g x =
      ∑ x, weight p x * ∑ a, p i a * g (Function.update x i a) := by
  let F := fun z : (ι → Ω) × Ω => weight p z.1 * p i z.2 * g z.1
  let e := (replace_twice (Ω := Ω) i).toPerm (replaceOne i)
  calc
    _ = ∑ z, F z := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      dsimp [F]
      rw [← sum_mul, ← mul_sum, hp, mul_one]
    _ = ∑ z, F (e z) := (Equiv.sum_comp e F).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      change weight p (Function.update x i a) * p i (x i) * g (Function.update x i a) = _
      rw [swap_weight, mul_assoc]

variable [Nonempty ι]

def largest (v : ι → ℝ) : ℝ := univ.sup' univ_nonempty v

/-- For a singleton the threshold is zero. -/
def remaining (v : ι → ℝ) (i : ι) : ℝ :=
  largest (fun j => if j = i then 0 else v j)

def payment (t b : ℝ) : ℝ := if t ≤ b then t / b else 0

omit [Fintype Ω] in
theorem remaining_update (D : ι → Ω → ℝ) (x : ι → Ω) (i : ι) (a : Ω) :
    remaining (fun j => D j (Function.update x i a j)) i =
    remaining (fun j => D j (x j)) i := by
  unfold remaining
  congr 1
  funext j
  by_cases h : j = i
  · simp [h]
  · simp [h, Function.update_of_ne]

/-- Remove one maximizer. Every other score is counted, including any
ties. Counting the removed score as well in a tie only increases the bound. -/
theorem pathwise {v : ι → ℝ} (hv : ∀ j, 0 < v j) :
    (∑ j, v j) / largest v - 1 ≤ ∑ i, payment (v i) (remaining v i) := by
  obtain ⟨j, hj, htop⟩ := exists_mem_eq_sup' (univ_nonempty (α := ι)) v
  have hm : largest v = v j := htop
  have hmax (i : ι) : v i ≤ largest v := le_sup' v (mem_univ i)
  have hi (i : ι) (hne : i ≠ j) : remaining v i = largest v := by
    apply le_antisymm
    · refine sup'_le univ_nonempty _ (fun k _ => ?_)
      split
      · exact (hv j).le.trans (hmax j)
      · exact hmax k
    · rw [hm]
      exact le_sup'_of_le _ hj (by simp [Ne.symm hne])
  calc
    _ = ∑ i ∈ univ.erase j, v i / largest v := by
      rw [← add_sum_erase univ v hj, add_div, hm, div_self (hv j).ne']
      simp only [div_eq_mul_inv, ← sum_mul]
      ring
    _ = ∑ i ∈ univ.erase j, payment (v i) (remaining v i) := by
      apply sum_congr rfl
      intro i h
      rw [hi i (mem_erase.mp h).1, payment, if_pos (hmax i)]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
      intro i _ _
      unfold payment
      split
      · next h => exact div_nonneg (hv i).le ((hv i).le.trans h)
      · exact le_rfl

private theorem payment_mean {p D : Ω → ℝ} {c : ℝ}
    (hD : ∀ a, 0 < D a) (hc : 0 ≤ c)
    (ht : ∀ b : ℝ, 0 < b → ∑ a, p a * (if D a ≤ b then D a else 0) ≤ c * b)
    (b : ℝ) :
    ∑ a, p a * payment (D a) b ≤ c := by
  by_cases hb : 0 < b
  · have eq (a : Ω) :
        p a * payment (D a) b = p a * (if D a ≤ b then D a else 0) * b⁻¹ := by
      by_cases h : D a ≤ b <;> simp [payment, h, div_eq_mul_inv, mul_assoc]
    simp_rw [eq]
    rw [← sum_mul, ← div_eq_mul_inv]
    exact (div_le_iff₀ hb).mpr (ht b hb)
  · have hn : ∀ a, ¬ D a ≤ b := fun a h => hb ((hD a).trans_le h)
    simpa [payment, hn] using hc

/-- For independent observations, one truncation estimate per marginal
suffices. Here the scores can be the information divided by the block
size. Conditioning on all other observations is implemented by resampling. -/
theorem sum_over_max {p D : ι → Ω → ℝ} {c : ι → ℝ}
    (hp : ∀ i a, 0 ≤ p i a) (hs : ∀ i, ∑ a, p i a = 1)
    (hD : ∀ i a, 0 < D i a) (hc : ∀ i, 0 ≤ c i)
    (ht : ∀ i, ∀ b : ℝ, 0 < b →
       ∑ a, p i a * (if D i a ≤ b then D i a else 0) ≤ c i * b) :
    ∑ x, weight p x * ((∑ j, D j (x j)) / largest (fun j => D j (x j)) - 1)
      ≤ ∑ i, c i := by
  let v := fun (x : ι → Ω) (j : ι) => D j (x j)
  let g := fun (i : ι) (x : ι → Ω) => payment (v x i) (remaining (v x) i)
  have hw (x : ι → Ω) : 0 ≤ weight p x := prod_nonneg fun j _ => hp j (x j)
  have hstep (i : ι) : ∑ x, weight p x * g i x ≤ c i := by
    rw [resample hs i]
    calc
      _ ≤ ∑ x, weight p x * c i := by
        refine sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left ?_ (hw x))
        simp only [g, v, Function.update_self, remaining_update]
        exact payment_mean (hD i) (hc i) (ht i) _
      _ = c i := by rw [← sum_mul, normalized hs, one_mul]
  calc
    _ ≤ ∑ x, weight p x * ∑ i, g i x :=
      sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (pathwise (v := v x) fun j => hD j (x j)) (hw x)
    _ = ∑ i, ∑ x, weight p x * g i x := by simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => hstep i

/-- The identical-marginal estimate of Section 2, including a single draw. -/
theorem replica_bound {p D : Ω → ℝ} {C H : ℝ}
    (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1) (hD : ∀ a, 0 < D a)
    (hC : 0 ≤ C) (hH : 0 < H)
    (ht : ∀ b : ℝ, 0 < b →
       ∑ a, p a * (if D a ≤ b then D a else 0) ≤ C * b / H) :
    ∑ x : ι → Ω, (∏ j, p (x j)) *
      ((∑ j, D (x j)) / largest (fun j => D (x j)) - 1) ≤
      C * (Fintype.card ι : ℝ) / H := by
  have ht' (b : ℝ) (hb : 0 < b) :
      ∑ a, p a * (if D a ≤ b then D a else 0) ≤ C / H * b := by
    rw [div_mul_eq_mul_div]
    exact ht b hb
  have hx := sum_over_max (ι := ι) (p := fun _ => p) (D := fun _ => D)
    (c := fun _ => C / H) (fun _ => hp) (fun _ => hs) (fun _ => hD)
    (fun _ => div_nonneg hC hH.le) (fun _ => ht')
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_comm] at hx
  exact hx

section Layers

open Real

/-- At positive sizes this is `1 + log (k/i)`. Writing the logarithms
separately makes the empty initial sum work with the same formula. -/
def profile (k i : ℕ) : ℝ := 1 + log k - log i

theorem profile_one {k i : ℕ} (hi : 0 < i) (hk : i ≤ k) : 1 ≤ profile k i := by
  have h : log i ≤ log k :=
    Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hk)
  unfold profile
  linarith

/-- The harmonic layer sum, with all constants independent of the last
layer. The first step works also at an empty prefix. -/
theorem profile_sum (k j : ℕ) :
    ∑ i ∈ range j, profile k (i+1) ≤ (j : ℝ) * (1 + profile k j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : (j : ℝ) * (log ((j : ℝ) + 1) - log j) ≤ 1 := by
      by_cases h : j = 0
      · simp [h]
      have hj : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h
      have h1 := Real.log_le_sub_one_of_pos (div_pos (show 0 < (j : ℝ) + 1 by linarith) hj)
      rw [Real.log_div (by linarith) hj.ne'] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hj.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hj.ne'] at h2
      linarith
    rw [sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    simp only [profile, Nat.cast_succ]
    linarith

/-- Probability of the layer indexed by the smaller side, combining
complementary layers. The middle layer is counted just once. -/
def layerMass (p : Ω → ℝ) (J : Ω → ℕ) (i : ℕ) : ℝ :=
  ∑ a, if J a = i then p a else 0

/-- If all scores retained by the cut have index at most `j`, charge
the whole initial segment. Monotonicity of the score in the index is
not needed. -/
theorem charge_prefix {p D : Ω → ℝ} {J : Ω → ℕ}
    {k j : ℕ} {B b : ℝ} (hp : ∀ a, 0 ≤ p a) (hB : 0 ≤ B)
    (hJ : ∀ a, 0 < J a) (hk : j ≤ k) (hcut : ∀ a, D a ≤ b → J a ≤ j)
    (hup : ∀ a, D a ≤ B * J a * profile k (J a)) :
    ∑ a, p a * (if D a ≤ b then D a else 0) ≤
      ∑ i ∈ range j, layerMass p J (i+1) * (B * ((i+1 : ℕ) : ℝ) * profile k (i+1)) := by
  let f (a : Ω) (i : ℕ) :=
    (if J a = i+1 then p a else 0) * (B * ↑(i+1 : ℕ) * profile k (i+1))
  have hn (a : Ω) (i : ℕ) (hi : i ∈ range j) : 0 ≤ f a i := by
    apply mul_nonneg
    · split
      · exact hp a
      · exact le_rfl
    · exact mul_nonneg (mul_nonneg hB (Nat.cast_nonneg _)) (zero_le_one.trans
        (profile_one (Nat.succ_pos i) ((Nat.succ_le_of_lt (mem_range.mp hi)).trans hk)))
  calc
    _ ≤ ∑ a, ∑ i ∈ range j, f a i := by
      apply sum_le_sum
      intro a _
      by_cases h : D a ≤ b
      · rw [if_pos h]
        have hj : J a - 1 ∈ range j := mem_range.mpr (by have := hcut a h; have := hJ a; omega)
        refine le_trans ?_ (single_le_sum (hn a) hj)
        simpa only [f, Nat.sub_add_cancel (hJ a), if_true] using
          (mul_le_mul_of_nonneg_left (hup a) (hp a))
      · rw [if_neg h, mul_zero]
        exact sum_nonneg (hn a)
    _ = _ := by
      rw [sum_comm]
      simp only [layerMass, sum_mul, f]

/-- From the layer mass and the two information comparisons, derive the
one-coordinate truncation estimate for every real threshold. -/
theorem truncated_moment {p D : Ω → ℝ} {J : Ω → ℕ} {k : ℕ}
    {A B H : ℝ} (hp : ∀ a, 0 ≤ p a)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 < H)
    (hJ : ∀ a, 0 < J a) (hk : ∀ a, J a ≤ k)
    (hmass : ∀ i : ℕ, 0 < i → i ≤ k → layerMass p J i * i ≤ A / H)
    (hup : ∀ a, D a ≤ B * J a * profile k (J a))
    (hlow : ∀ a, ↑(J a) * profile k (J a) ≤ B * D a)
    (b : ℝ) (hb : 0 < b) :
    ∑ a, p a * (if D a ≤ b then D a else 0) ≤ 2 * A * B ^ 2 * b / H := by
  let s := univ.filter fun a => D a ≤ b
  have hc : 0 ≤ A / H * B := mul_nonneg (div_nonneg hA hH.le) hB
  by_cases hs : s.Nonempty
  · obtain ⟨a, ha, hm⟩ := exists_max_image s J hs
    have hc' (x : Ω) (hx : D x ≤ b) := hm x (mem_filter.mpr ⟨mem_univ _, hx⟩)
    have hd := (hlow a).trans (mul_le_mul_of_nonneg_left (mem_filter.mp ha).2 hB)
    have inj : 1 ≤ profile k (J a) := profile_one (hJ a) (hk a)
    have hj : (J a : ℝ) * (1 + profile k (J a)) ≤ 2 * (B * b) := by
      have haux := mul_le_mul_of_nonneg_left inj (Nat.cast_nonneg (α := ℝ) (J a))
      linarith
    refine (charge_prefix hp hB hJ (hk a) hc' hup).trans ?_
    calc
      _ ≤ ∑ i ∈ range (J a), A / H * B * profile k (i+1) := by
        apply sum_le_sum
        intro i hi
        have hi' : i+1 ≤ k := (Nat.succ_le_of_lt (mem_range.mp hi)).trans (hk a)
        have h := mul_le_mul_of_nonneg_right (hmass (i+1) (Nat.succ_pos i) hi') hB
        have he := mul_le_mul_of_nonneg_right h
          (zero_le_one.trans (profile_one (Nat.succ_pos i) hi'))
        exact le_trans (le_of_eq (by ring)) he
      _ = A / H * B * ∑ i ∈ range (J a), profile k (i+1) := (mul_sum ..).symm
      _ ≤ A / H * B * (2 * (B * b)) :=
        mul_le_mul_of_nonneg_left ((profile_sum _ _).trans hj) hc
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · have hn (a : Ω) : ¬D a ≤ b := fun h => hs ⟨a, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    simp only [if_neg (hn _), mul_zero, sum_const_zero]
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA) (sq_nonneg B)) hb.le) hH.le

end Layers

/-- The Boolean application from the two layer estimates in the article.
The mass bound is on the smaller side; grouping two complementary
layers may be absorbed into A. The ratio is unchanged by dividing every
score by the common block length. -/
theorem layer_replica_bound {p D : Ω → ℝ} {J : Ω → ℕ} {k : ℕ}
    {A B H : ℝ} (hp : ∀ a, 0 ≤ p a) (hs : ∑ a, p a = 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 < H)
    (hJ : ∀ a, 0 < J a) (hk : ∀ a, J a ≤ k)
    (hmass : ∀ i : ℕ, 0 < i → i ≤ k → layerMass p J i * i ≤ A / H)
    (hup : ∀ a, D a ≤ B * J a * profile k (J a))
    (hlow : ∀ a, ↑(J a) * profile k (J a) ≤ B * D a) :
    ∑ x : ι → Ω, (∏ j, p (x j)) *
      ((∑ j, D (x j)) / largest (fun j => D (x j)) - 1) ≤
      2 * A * B ^ 2 * (Fintype.card ι : ℝ) / H := by
  have hd (a : Ω) : 0 < D a := by
    have h1 : (0 : ℝ) < ↑(J a) := by exact_mod_cast hJ a
    have h2 := zero_lt_one.trans_le (profile_one (hJ a) (hk a))
    exact pos_of_mul_pos_right ((mul_pos h1 h2).trans_le (hlow a)) hB
  exact replica_bound hp hs hd (mul_nonneg (mul_nonneg zero_le_two hA) (sq_nonneg B))
    hH (truncated_moment hp hA hB hH hJ hk hmass hup hlow)

end BooleanReplicas
