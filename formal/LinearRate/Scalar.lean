import ChainDynamics.Step

/-! A cubic supporting-line estimate implies quadratic decay of the potential
and a linear-in-rank bound on the squared tail divided by the first term. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross Finset

def root (A v : ℝ) : ℝ := Real.sqrt (v / A)

theorem root_nonneg (A v : ℝ) : 0 ≤ root A v := Real.sqrt_nonneg _

theorem root_value {A v : ℝ} (hA : 0 < A) (hv : 0 ≤ v) :
    A * (root A v)^2 = v := by
  rw [root, Real.sq_sqrt (div_nonneg hv hA.le), mul_div_cancel₀ _ hA.ne']

theorem root_step {A K v w : ℝ} (hA : 0 < A) (hK : 0 < K) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hk : ∀ t : ℝ, 0 ≤ t → 3 * (t * v - A * (t^3 / 3)) ≤ K * (v - w)) :
    root A w ≤ root A v ∧ (root A v)^2 ≤ K * (root A v - root A w) := by
  let x := root A v
  let y := root A w
  have hp : 0 ≤ x := root_nonneg _ _
  have hq : 0 ≤ y := root_nonneg _ _
  have he : A * x^2 = v := root_value hA hv
  have hf : A * y^2 = w := root_value hA hw
  have hmono : y ≤ x := by
    have h := hk 0 le_rfl
    have hm : w ≤ v := sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (show 0 ≤ K * (v - w) by linarith only [h]) hK)
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hm hA.le)
  refine ⟨hmono, ?_⟩
  change x^2 ≤ K * (x - y)
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz, le_antisymm (hmono.trans_eq hz.symm) hq]
    simp
  have hgain : 2 * x^3 ≤ K * (x^2 - y^2) := by
    apply le_of_mul_le_mul_left _ hA
    have h := hk x hp
    rw [← he, ← hf] at h
    linarith only [h]
  apply le_of_mul_le_mul_left _ hpos
  linarith only [hgain, mul_nonneg hK.le (sq_nonneg (x - y))]

theorem quadratic_rate {A K : ℝ} {v : ℕ → ℝ} (hA : 0 < A) (hK : 0 < K)
    (hv : ∀ n, 0 ≤ v n) (h0 : v 0 ≤ A)
    (hk : ∀ n (t : ℝ), 0 ≤ t → 3 * (t * v n - A * (t^3 / 3)) ≤ K * (v n - v (n+1)))
    (n : ℕ) : v n ≤ K^2 * A / ((n : ℝ) + K)^2 := by
  let x := fun i => root A (v i)
  have hs (i : ℕ) := root_step hA hK (hv i) (hv (i + 1)) (hk i)
  have hx : x 0 ≤ 1 := by
    have h : (x 0)^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ hA
      rw [show A * x 0 ^ 2 = v 0 from root_value hA (hv 0), mul_one]
      exact h0
    nlinarith
  have hh : K * x 0 ≤ K := mul_le_of_le_one_right hK.le hx
  have hb := reciprocal_decay (T := x) (fun _ => root_nonneg _ _)
    (fun i => (hs i).1) (fun i => (hs i).2) hh n
  have hsquare := pow_le_pow_left₀
    (mul_nonneg (by positivity : 0 ≤ (n : ℝ) + K) (show 0 ≤ x n from root_nonneg _ _)) hb 2
  rw [le_div_iff₀ (by positivity)]
  have h := mul_le_mul_of_nonneg_left hsquare hA.le
  rw [← root_value hA (hv n)]
  change A * x n ^ 2 * ((n : ℝ) + K)^2 ≤ K^2 * A
  linarith only [h]

theorem one_term {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) :
    C / (t + 1)^2 ≤ C / t - C / (t + 1) := by
  have h : 0 < t + 1 := by linarith
  field_simp
  linarith

theorem shifted_tail {K A : ℝ} {p : ℕ → ℝ}
    (hK : 1 < K) (hA : 0 < A) (hp : ∀ n, 0 ≤ p n)
    (hb : ∀ n, p n ≤ K^2 * A / ((n : ℝ) + K)^2) (n : ℕ) :
    (∑' i, p (i+n)) ≤ K^2 * A / ((n : ℝ) + K - 1) := by
  let b := fun i : ℕ => K^2 * A / ((i : ℝ) + K - 1)
  have hh (i : ℕ) : p i ≤ b i - b (i+1) := by
    have t : 0 < (i : ℝ) + K - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h := one_term (show 0 ≤ K^2 * A by positivity) t
    rw [sub_add_cancel] at h
    simp only [b, Nat.cast_add, Nat.cast_one]
    rw [show (i : ℝ) + 1 + K - 1 = i + K by ring]
    exact (hb i).trans h
  apply Real.tsum_le_of_sum_range_le (fun i => hp _)
  intro m
  have ht : 0 < ((m + n : ℕ) : ℝ) + K - 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (m+n)]
  have he : 0 ≤ b (m+n) := div_nonneg (by positivity) ht.le
  calc
    _ ≤ ∑ i ∈ range m, (b (i+n) - b (i+1+n)) := by
      apply sum_le_sum
      intro i _
      rw [show i+1+n = i+n+1 by omega]
      exact hh _
    _ = b n - b (m+n) := by
      have heq (j : ℕ) : (∑ i ∈ range j, (b (i+n) - b (i+1+n))) = b n - b (j+n) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [sum_range_succ, ih]
          ring
      exact heq m
    _ ≤ b n := sub_le_self _ he

theorem square_tail {K A : ℝ} {p : ℕ → ℝ}
    (hK : 2 ≤ K) (hA : 0 < A) (hp : ∀ n, 0 ≤ p n)
    (hm : Antitone p) (hs : Summable p)
    (hb : ∀ n, p n ≤ K^2 * A / ((n : ℝ) + K)^2) :
    (∑' i, p i)^2 ≤ 4 * K^2 * A * p 0 := by
  have hk : 0 < K := by linarith
  rcases (hp 0).eq_or_lt with h | h
  · have hz (i : ℕ) : p i = 0 :=
      le_antisymm ((hm (Nat.zero_le i)).trans_eq h.symm) (hp i)
    simp [hz]
  let x := root A (p 0)
  have hx : 0 < x := Real.sqrt_pos.mpr (div_pos h hA)
  have he : A * x^2 = p 0 := root_value hA h.le
  let m := ⌊K / x⌋₊
  have hfloor : (m : ℝ) ≤ K / x := Nat.floor_le (by positivity)
  have hl : K / x ≤ (m : ℝ) + K - 1 := by
    have h1 : K / x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hK, h1]
  have hpref : ∑ i ∈ range m, p i ≤ K * A * x := by
    calc
      _ ≤ ∑ _i ∈ range m, p 0 := sum_le_sum (fun i _ => hm (Nat.zero_le i))
      _ = (m : ℝ) * p 0 := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ K / x * p 0 := mul_le_mul_of_nonneg_right hfloor h.le
      _ = K * A * x := by rw [← he]; field_simp
  have hend : (∑' i, p (i+m)) ≤ K * A * x := by
    calc
      _ ≤ K^2 * A / ((m : ℝ) + K - 1) :=
        shifted_tail (by linarith : 1 < K) hA hp hb m
      _ ≤ K^2 * A / (K / x) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ = K * A * x := by field_simp
  have hsum : (∑' i, p i) ≤ 2 * K * A * x := by
    rw [← hs.sum_add_tsum_nat_add m]
    linarith only [hpref, hend]
  refine (pow_le_pow_left₀ (tsum_nonneg hp) hsum 2).trans_eq ?_
  rw [← he]
  ring

end LinearRate
