import QuarterGap.Transverse

/-! Candidate high cells must be close. The shell containing a given
low pair is computed directly from its distance. -/

noncomputable section

namespace QuarterGap

open Finset Real

variable {A : Type*} {X Y : A → ℝ} {a b : A} {k i : ℕ} {C : ℝ}

def cell (X : A → ℝ) (a : A) := ⌊X a⌋

theorem near_cell {m : Param k} (h : observe X Y m b = observe X Y m a)
    (hy : |Y b - Y a| ≤ C * width k i) :
    |(cell X b : ℝ) - X a| ≤ 2 + 2 * (C * width k i) := by
  have hm : |dilation m * (Y b-Y a)| ≤ 2 * (C * width k i) := by
    rw [abs_mul]
    exact mul_le_mul (dilation_abs m) hy (abs_nonneg _) (by norm_num)
  have hx := observe_diff h
  unfold cell
  rw [abs_le] at hx hm ⊢
  constructor <;> linarith [Int.floor_le (X b),Int.lt_floor_add_one (X b)]

theorem candidate_spec [Fintype A] {B J : Type*} [Fintype B] [DecidableEq J]
    {D s : A → ℕ} {Z : B → A → J} (hb : b ∈ candidates D Z a s i) :
    s b = i ∧ D b = D a ∧ ∃ m, Z m b = Z m a :=
  (mem_filter.mp hb).2

theorem cell_count [Fintype A] {s : A → ℕ} (D : A → ℕ) {e : ℝ} (hC : 0 ≤ C)
    (he : 5 + 4*C ≤ exp e) (hi : i ≤ k)
    (hy : ∀ b, s b = i → |Y b - Y a| ≤ C * width k i) :
    (((candidates D (observe X Y (k := k)) a s i).image (cell X)).card : ℝ)
        ≤ exp (e + bits k - bits i) := by
  let T := (candidates D (observe X Y (k := k)) a s i).image (cell X)
  have hu (x : ℤ) (hx : x ∈ T) : |(x : ℝ) - X a| ≤ 2 + 2 * (C * width k i) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    obtain ⟨hs,_,m,hm⟩ := candidate_spec hb
    exact near_cell hm (hy b hs)
  have hdiam (x) (hx : x ∈ T) (y) (hy' : y ∈ T) :
      (x : ℝ) - y ≤ 4 + 4 * (C * width k i) := by
    linarith [(abs_le.mp (hu x hx)).2, (abs_le.mp (hu y hy')).1]
  have hw := width_one hi
  have h₀ := zero_le_one.trans hw
  have hc := integer_count T (by positivity) hdiam
  rw [add_sub_assoc,exp_add]
  change (T.card : ℝ) ≤ exp e * width k i
  linarith [mul_le_mul_of_nonneg_right he h₀]

theorem width_succ (k i : ℕ) : width k i = 2 * width k (i+1) := by
  rw [width_value,width_value,pow_succ]
  field_simp

theorem level_exists (k : ℕ) (hC : 1 ≤ C) {d : ℝ} (hd : d ≤ C * 2^k) :
    ∃ i ≤ k, d ≤ C * width k i ∧ (i < k → width k i ≤ 2*d) := by
  let s := (range (k+1)).filter (fun i => d ≤ C * width k i)
  have hs : s.Nonempty := by
    refine ⟨0,mem_filter.mpr ⟨by simp,?_⟩⟩
    simpa [width_value] using hd
  let i := s.max' hs
  have hm := mem_filter.mp (s.max'_mem hs)
  refine ⟨i,Nat.le_of_lt_succ (mem_range.mp hm.1),hm.2,?_⟩
  intro hi
  by_contra! hx
  have hu : i+1 ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.succ_lt_succ hi),?_⟩
    have hw := width_one (Nat.succ_le_of_lt hi)
    rw [width_succ] at hx
    exact (show d ≤ width k (i+1) by linarith).trans
      (le_mul_of_one_le_left (zero_le_one.trans hw) hC)
  exact (Nat.not_succ_le_self i) (s.le_max' _ hu)

end QuarterGap
