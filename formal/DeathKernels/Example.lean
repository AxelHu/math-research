import DeathKernels.Walk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! A quadratic rate grid and a rank-two commuting kernel. -/

noncomputable section
namespace DeathKernels.Example

def grid : Rates where
  x n := n * ((n : ℝ)+3/2)
  zero := by simp
  strict := by
    intro n m h
    have hh : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr h
    nlinarith [mul_lt_mul_of_pos_right hh (show 0 < (m : ℝ) by
      exact lt_of_le_of_lt (Nat.cast_nonneg n) hh),
      mul_le_mul_of_nonneg_left hh.le (Nat.cast_nonneg (α := ℝ) n)]

def u (n : ℕ) : ℝ := 2*(n : ℝ) / (2*n+5)

theorem u_mem (n : ℕ) : u n ∈ Set.Icc (0 : ℝ) 1 := by
  unfold u
  have h := Nat.cast_nonneg (α := ℝ) n
  have hp : 0 < 2*(n : ℝ)+5 := by linarith
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_iff₀ hp).mpr (by linarith)⟩

theorem u_step (n : ℕ) :
    grid.x n * (u n - u (n-1)) = grid.x 1 * u n := by
  cases n with
  | zero => simp [u, grid]
  | succ n =>
    simp only [grid, u, Nat.succ_sub_one, Nat.cast_succ]
    field_simp
    ring

/-- A probability supported at 0 and k when p is in the unit interval. -/
def branch (p : ℝ) (k j : ℕ) : ℝ :=
  (if j = 0 then 1-p else 0) + (if j = k then p else 0)

theorem branch_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (k j : ℕ) :
    0 ≤ branch p k j := by
  unfold branch
  apply add_nonneg
  · split
    · exact sub_nonneg.mpr hp.2
    · exact le_rfl
  · split
    · exact hp.1
    · exact le_rfl

theorem branch_sum (p : ℝ) (k : ℕ) : HasSum (branch p k) 1 := by
  have h := (hasSum_ite_eq 0 (1-p)).add (hasSum_ite_eq k p)
  simpa only [sub_add_cancel] using h

theorem branch_apply (p : ℝ) (k : ℕ) (f : ℕ → ℝ) :
    (∑' j, branch p k j * f j) = (1-p) * f 0 + p * f k := by
  have h := (hasSum_ite_eq 0 ((1-p)*f 0)).add (hasSum_ite_eq k (p*f k))
  rw [← h.tsum_eq]
  apply tsum_congr
  intro j
  simp only [branch, add_mul, ite_mul, zero_mul]
  split_ifs <;> subst_vars <;> rfl

def target (n : ℕ) := branch (7 * u n / 8) 1

def root (n : ℕ) :=
  if n ≤ 3 then branch (7 * u n / 4) 1 else branch (11 * u n / 12) 3

theorem target_stochastic : Stochastic target := by
  refine ⟨fun n j => branch_nonneg ?_ 1 j, fun _ => branch_sum _ _⟩
  obtain ⟨h1,h2⟩ := u_mem n
  constructor <;> linarith

theorem root_stochastic : Stochastic root := by
  constructor
  · intro n j
    unfold root
    split
    · rename_i hn
      apply branch_nonneg
      interval_cases n <;> norm_num [u, Set.mem_Icc]
    · apply branch_nonneg
      obtain ⟨h1,h2⟩ := u_mem n
      constructor <;> linarith
  · intro n
    unfold root
    split <;> exact branch_sum _ _

theorem target_lower : Lower target := by
  intro n j h
  by_cases h1 : j = 1
  · subst j
    have hn : n = 0 := by omega
    simp [hn, target, branch, u]
  · simp [target, branch, h1, (show j ≠ 0 by omega)]


theorem target_local : grid.localEquation target := by
  intro n j
  match j with
  | 0 =>
    simp only [target, branch, grid.zero, ↓reduceIte, Nat.zero_ne_one,
      Nat.one_ne_zero, add_zero, zero_add, sub_zero]
    linarith only [u_step n]
  | 1 =>
    norm_num [target, branch]
    linarith only [u_step n]
  | j+2 => simp [target, branch]

theorem target_commutes (t : ℝ) : CommutesViaSums (grid.transition t) target := by
  have h := (grid.classification target_lower).mp
    ((grid.commutes_iff target_lower).mpr target_local)
  exact h.symm ▸ (grid.newton_commutes (diag target) t)

def SquaresTo (S K : Kernel) : Prop :=
  ∀ n j, (∑' i, S n i * S i j) = K n j

theorem root_square : SquaresTo root target := by
  intro n j
  unfold root
  split
  · rw [branch_apply]
    norm_num [target, branch, u]
    split_ifs <;> ring
  · rw [branch_apply]
    norm_num [target, branch, u]
    split_ifs <;> ring


theorem no_commuting_square {t : ℝ} (ht : 0 < t) (S : Kernel)
    (hs : Stochastic S) (hc : CommutesViaSums (grid.transition t) S)
    (hr : SquaresTo S target) : False := by
  obtain ⟨a,_,_,rfl⟩ := (grid.positive_time ht S).mp ⟨hs,hc⟩
  have hsq (i : ℕ) : a i * a i = target i i := by
    have h := hr i i
    rw [(grid.newton_lower a).tsum_mul] at h
    change diag (mul _ _) i = _ at h
    rwa [diag_mul (grid.newton_lower a), grid.newton_diag] at h
  have h1 : a 1 = 1/2 := by
    have h := hsq 1
    norm_num [target, branch, u] at h
    have hp := hs.nonneg 1 1
    change 0 ≤ diag (grid.newton a) 1 at hp
    rw [grid.newton_diag] at hp
    nlinarith
  have hz (i : ℕ) (hi : 1 < i) : a i = 0 := by
    have h := hsq i
    simpa [target, branch, (show i ≠ 0 by omega), hi.ne'] using h
  have h2 := hz 2 (by decide)
  have h3 := hz 3 (by decide)
  have h4 := hz 4 (by decide)
  have he : grid.newton a 4 1 = 14/13 := by
    norm_num [Rates.newton, Rates.factor, Rates.coeff, grid, h1, h2, h3, h4]
  linarith only [he, hs.bound 4 1]

/-- A square in stochastic kernels but not in the positive-time commutant. -/
theorem strict_gap {t : ℝ} (ht : 0 < t) :
    Stochastic target ∧ CommutesViaSums (grid.transition t) target ∧
    (∃ S, Stochastic S ∧ walk S 2 = target) ∧
    ¬ ∃ S, Stochastic S ∧ CommutesViaSums (grid.transition t) S ∧ walk S 2 = target := by
  refine ⟨target_stochastic, target_commutes t, ⟨root, root_stochastic, ?_⟩, ?_⟩
  · funext i j
    rw [walk_two]
    exact root_square i j
  · rintro ⟨S,hs,hc,he⟩
    apply no_commuting_square ht S hs hc
    intro i j
    rw [← walk_two, he]


end DeathKernels.Example
