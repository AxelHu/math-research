import SpectralSampling.Law
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Simultaneous phase return with the explicit period budget

The bins are half-open and the argument allows phase zero and coincident
eigenvalues in the first coordinate of a joint spectrum.
-/

namespace SpectralSampling
noncomputable section
open Real

def unitPhase (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))

theorem unitPhase_bound (x : ℝ) : ‖unitPhase x - 1‖ ≤ 8 * |x| := by
  unfold unitPhase
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos
    (show (0:ℝ) < 2 by norm_num)]
  have h := Real.abs_sin_le_abs (x := 2*π*x/2)
  rw [show 2*π*x/2 = π*x by ring, abs_mul, abs_of_pos Real.pi_pos] at h
  rw [show 2*π*x/2 = π*x by ring]
  linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (abs_nonneg x)]

theorem unitPhase_sub_fract (x y : ℝ) :
    unitPhase (x-y) = unitPhase (Int.fract x - Int.fract y) := by
  let a : ℤ := ⌊x⌋ - ⌊y⌋
  have he : Complex.I * ((2*π*(x-y) : ℝ) : ℂ) =
      Complex.I * ((2*π*(Int.fract x - Int.fract y) : ℝ) : ℂ) +
      (a:ℂ) * (2 * (π:ℂ) * Complex.I) := by
    unfold a Int.fract
    push_cast
    ring
  unfold unitPhase
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

variable {q M : ℕ}

def bin (hq : 0 < q) (x : ℝ) : Fin q :=
  ⟨⌊(q:ℝ) * Int.fract x⌋₊, by
    have h : 0 < (q:ℝ) := by exact_mod_cast hq
    apply (Nat.floor_lt (mul_nonneg h.le (Int.fract_nonneg x))).mpr
    exact mul_lt_of_lt_one_right h (Int.fract_lt_one x)⟩

theorem bin_close (hq : 0 < q) (x y : ℝ) (he : bin hq x = bin hq y) :
    |Int.fract x - Int.fract y| ≤ 1/(q:ℝ) := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg x))
  have hy := Nat.floor_le (mul_nonneg hp.le (Int.fract_nonneg y))
  have ht := Nat.lt_floor_add_one ((q:ℝ)*Int.fract x)
  have hu := Nat.lt_floor_add_one ((q:ℝ)*Int.fract y)
  have h : ⌊(q:ℝ)*Int.fract x⌋₊ = ⌊(q:ℝ)*Int.fract y⌋₊ := congrArg Fin.val he
  rw [h] at hx ht
  rw [abs_le]
  constructor
  · rw [← neg_div, div_le_iff₀ hp]
    linarith
  · rw [le_div_iff₀ hp]
    linarith

def binCount (M : ℕ) : ℕ := ⌈32 * √(M:ℝ)⌉₊

def periodBudget (M : ℕ) : ℕ := binCount M ^ M

theorem phase_return (hM : 0 < M) (θ : ℕ → ℝ) :
    ∃ r : ℕ, 0 < r ∧ r ≤ periodBudget M ∧
      ∀ i < M, ‖unitPhase ((r:ℝ)*θ i) - 1‖ ≤ 1/(4*√(M:ℝ)) := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hs : 0 < √(M:ℝ) := Real.sqrt_pos.mpr hp
  have hq : 0 < binCount M := Nat.ceil_pos.mpr (by positivity)
  let code : Fin (periodBudget M+1) → Fin M → Fin (binCount M) :=
    fun j i => bin hq ((j.val:ℝ)*θ i.val)
  obtain ⟨a,b,hab,hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code
    (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
        exact Nat.lt_succ_self _)
  have hex : ∃ i j, i < j ∧ code i = code j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,hcode⟩
    · exact ⟨b,a,h,hcode.symm⟩
  obtain ⟨i,j,hij,h⟩ := hex
  have hlt : i.val < j.val := hij
  refine ⟨j.val-i.val, by omega, by omega, ?_⟩
  intro k hk
  have hbin : bin hq ((j.val:ℝ)*θ k) = bin hq ((i.val:ℝ)*θ k) :=
    congrFun h.symm (⟨k,hk⟩ : Fin M)
  rw [Nat.cast_sub hlt.le, sub_mul, unitPhase_sub_fract]
  refine (unitPhase_bound _).trans ((mul_le_mul_of_nonneg_left
      (bin_close hq _ _ hbin) (by norm_num : (0:ℝ) ≤ 8)).trans ?_)
  have hqc : 0 < (binCount M : ℝ) := by exact_mod_cast hq
  rw [← mul_div_assoc, div_le_div_iff₀ hqc (by positivity)]
  have he : 32*√(M:ℝ) ≤ (binCount M:ℝ) := Nat.le_ceil _
  linarith

end
end SpectralSampling
