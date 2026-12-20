import DeathKernels.Generator
import Mathlib.Tactic.Ring

/-! Signed divided differences, their positive factors, and Newton rows. -/

noncomputable section
namespace DeathKernels.Rates

variable (R : Rates)

def coeff (a : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => a i
  | d+1 => (coeff a i d - coeff a (i+1) d) / (R.x (i+d+1) - R.x i)

def CompletelyMonotone (a : ℕ → ℝ) : Prop :=
  ∀ i d, 0 ≤ R.coeff a i d

def factor (i : ℕ) : ℕ → ℝ
  | 0 => 1
  | d+1 => R.x (i+d+1) * factor i d

theorem factor_first (i d : ℕ) :
    R.factor i (d+1) = R.x (i+1) * R.factor (i+1) d := by
  induction d with
  | zero => simp [factor]
  | succ d ih =>
    rw [factor, ih, factor, show i+1+d+1 = i+(d+1)+1 by omega]
    ring

theorem factor_pos (i d : ℕ) : 0 < R.factor i d := by
  induction d with
  | zero => rw [factor]; exact zero_lt_one
  | succ d ih => rw [factor]; exact mul_pos (R.pos (Nat.succ_pos _)) ih

def newton (a : ℕ → ℝ) (n i : ℕ) :=
  if i ≤ n then R.factor i (n-i) * R.coeff a i (n-i) else 0

theorem newton_lower (a : ℕ → ℝ) : Lower (R.newton a) := by
  intro n i h
  exact if_neg (not_le.mpr h)

theorem newton_diag (a : ℕ → ℝ) : diag (R.newton a) = a := by
  funext i
  simp [diag, newton, factor, coeff]

theorem entry (a : ℕ → ℝ) (i d : ℕ) :
    R.newton a (i+d) i = R.factor i d * R.coeff a i d := by
  simp [newton]

theorem nonneg_iff (a : ℕ → ℝ) :
    (∀ n i, 0 ≤ R.newton a n i) ↔ R.CompletelyMonotone a := by
  constructor
  · intro h i d
    have hh := h (i+d) i
    rw [entry] at hh
    exact nonneg_of_mul_nonneg_right hh (R.factor_pos i d)
  · intro h n i
    unfold newton
    split
    · exact mul_nonneg (R.factor_pos _ _).le (h _ _)
    · exact le_rfl

theorem newton_step (a : ℕ → ℝ) (i d : ℕ) :
    (R.x (i+d+1) - R.x i) * R.newton a (i+d+1) i =
    R.x (i+d+1) * R.newton a (i+d) i -
      R.x (i+1) * R.newton a (i+d+1) (i+1) := by
  rw [entry, show i+d+1 = i+(d+1) by omega, entry,
    show i+(d+1) = i+1+d by omega, entry]
  have hp : R.x (i+d+1) - R.x i ≠ 0 := ne_of_gt (sub_pos.mpr (R.strict (by omega)))
  have hf := R.factor_first i d
  rw [coeff, show i+1+d = i+d+1 by omega, mul_left_comm,
    mul_div_cancel₀ _ hp, mul_sub]
  rw [← mul_assoc (R.x (i+1)), ← hf, factor]
  ring

theorem commutes_newton (a : ℕ → ℝ) : Commutes R.gen (R.newton a) := by
  apply (R.commutes_iff (R.newton_lower a)).mpr
  intro n j
  rcases lt_trichotomy n j with h | rfl | h
  · rw [R.newton_lower a h, R.newton_lower a (show n-1 < j by omega),
      R.newton_lower a (show n < j+1 by omega)]
    ring
  · rw [sub_self, R.newton_lower a (show n < n+1 by omega)]
    cases n with
    | zero => rw [R.zero]; ring
    | succ n =>
      rw [R.newton_lower a (show n+1-1 < n+1 by omega)]
      ring
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ n by omega)
    rw [show n = j+d+1 by omega, Nat.add_sub_cancel]
    exact R.newton_step a j d

theorem classification {K : Kernel} (hK : Lower K) :
    Commutes R.gen K ↔ K = R.newton (diag K) := by
  constructor
  · intro hc
    exact determined_by_diagonal R.lower R.simple hK (R.newton_lower _)
      hc (R.commutes_newton _) (R.newton_diag _).symm
  · intro h
    exact h.symm ▸ R.commutes_newton _

end DeathKernels.Rates
