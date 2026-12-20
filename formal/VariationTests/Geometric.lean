import VariationTests.Words

/-! Exponential decay over consecutive times implies a uniform row bound.
The last block may be short, and no relation is required across blocks. -/

noncomputable section
namespace VariationTests
open Finset Real
open scoped InnerProductSpace

def lag (i j : ℕ) := i - j + (j - i)

theorem lag_comm (i j : ℕ) : lag i j = lag j i := Nat.add_comm _ _

theorem geom_cap (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    (∑ j ∈ range n, a ^ j) ≤ 1 / (1 - a) := by
  rw [le_div_iff₀ (sub_pos.mpr h1), geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg ha _)

theorem geom_row {i n : ℕ} (hi : i < n) {a : ℝ} (ha : 0 ≤ a) (h1 : a < 1) :
    (∑ j ∈ range n, a ^ lag i j) ≤ 2 / (1 - a) := by
  have left : (∑ j ∈ range i, a ^ lag i j) ≤ 1 / (1-a) := by
    refine le_trans ?_ (geom_cap i ha h1)
    rw [← sum_range_reflect (fun k => a ^ k)]
    refine sum_le_sum fun j hj => ?_
    have := mem_range.mp hj
    apply pow_le_pow_of_le_one ha h1.le
    unfold lag
    omega
  have right : (∑ j ∈ range (n - i), a ^ lag i (i + j)) ≤ 1 / (1-a) := by
    simpa [lag] using geom_cap (n-i) ha h1
  have split := sum_range_add (fun j => a ^ lag i j) i (n-i)
  rw [Nat.add_sub_of_le hi.le] at split
  rw [split]
  refine (add_le_add left right).trans ?_
  rw [← add_div]
  norm_num

def timeBlock (n b i : ℕ) : Fin (n/b+1) :=
  ⟨min i n / b, Nat.lt_succ_of_le (Nat.div_le_div_right (min_le_right i n))⟩

theorem same_block {n b i j : ℕ} (hb : 0 < b) (hi : i < n) (hj : j < n)
    (he : timeBlock n b i = timeBlock n b j) : lag i j < b := by
  have eq : i / b = j / b := by
    simpa [timeBlock, min_eq_left hi.le, min_eq_left hj.le] using congrArg Fin.val he
  have h1 := Nat.div_mul_le_self i b
  have h2 := Nat.div_mul_le_self j b
  have h3 := Nat.lt_div_mul_add (a := i) hb
  have h4 := Nat.lt_div_mul_add (a := j) hb
  rw [eq] at h1 h3
  unfold lag
  omega

variable {D Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {v : ℕ → Y → D → E} {n b : ℕ} {C a : ℝ}

theorem exponential_window (hb : 0 < b) (hC : 0 ≤ C) (ha : 0 ≤ a) (h1 : a < 1)
    (decay : ∀ i < n, ∀ j < n, lag i j < b →
      ∀ s t d e, |⟪v i s d, v j t e⟫_ℝ| ≤ C * a ^ lag i j) :
    Window n (timeBlock n b) v (fun i j => C * a ^ lag i j) (C * (2 / (1-a))) := by
  constructor
  · intro i j
    positivity
  · intro i j
    rw [lag_comm i j]
  · intro i hi
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (geom_row hi ha h1)) hC
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => pow_nonneg ha _
  · intro i hi j hj he
    exact decay i hi j hj (same_block hb hi hj he)

/-- The observation and the measure are arbitrary. Uniform digit
centering and the short-range Gram bound are the only analytic inputs. -/
theorem short_window {Ω : Type*} [Fintype Ω]
    [Fintype D] [Nonempty D] [DecidableEq D]
    (d : ℕ → Ω → D) (pad : D) {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hb : 0 < b) (hC : 0 ≤ C) (ha : 0 ≤ a) (h1 : a < 1)
    {v : ℕ → (Fin n → D) → D → E}
    (decay : ∀ i < n, ∀ j < n, lag i j < b →
      ∀ s t f e, |⟪v i s f, v j t e⟫_ℝ| ≤ C * a ^ lag i j)
    (zero : ∀ i < n, ∀ t, ∑ e, v i t e = 0) :
    (∑ x, w x * ‖∑ i ∈ range n, v i (suffix n pad d (i+1) x) (d i x)‖ ^ 2) ≤
      2 * n * (C * (2 / (1-a))) * (∑ x, w x) +
      8 * ((n/b+1 : ℕ) : ℝ) * (C * (2 / (1-a))) * wordKL n w d := by
  have hn : 0 ≤ C * (2 / (1-a)) :=
    mul_nonneg hC (div_nonneg (by norm_num) (sub_nonneg.mpr h1.le))
  simpa only [Fintype.card_fin] using word_second_moment d pad hw hn
    (exponential_window hb hC ha h1 decay) zero

end VariationTests
