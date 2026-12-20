import BooleanMixing.Interlace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The lattice of frequencies and the removable values at its nodes. -/

noncomputable section
namespace BooleanMixing

open Set Filter Topology

def frequency (n : ℕ) : ℝ := (n + 1 : ℝ) * (2 * Real.pi)

theorem frequency_pos (n : ℕ) : 0 < frequency n := by
  unfold frequency
  positivity

theorem frequency_strict : StrictMono frequency := by
  intro i j hij
  have h : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  exact mul_lt_mul_of_pos_right (by linarith : (i : ℝ) + 1 < (j : ℝ) + 1)
    (by positivity : 0 < 2 * Real.pi)

theorem frequency_poles : Tendsto (fun n => (frequency n)^2) atTop atTop := by
  refine tendsto_atTop.2 (fun b => ?_)
  have hp : 0 < 2 * Real.pi := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((|b| + 1) / (2 * Real.pi))
  filter_upwards [eventually_ge_atTop n] with k hk
  have he : (n : ℝ) ≤ k := by exact_mod_cast hk
  have hg : |b| + 1 < frequency k := by
    apply (div_lt_iff₀ hp).mp
    linarith only [he, hn]
  nlinarith only [le_abs_self b, abs_nonneg b, hg, sq_nonneg (frequency k - 1)]

/-- The indexing starts with the frequency 2π at index zero. -/
def lattice (b : ℕ → ℝ) (hb : ∀ i, 0 < b i) (ht : HasSum b 1) : Spectrum where
  pole n := frequency n ^ 2
  weight := b
  pos n := sq_pos_of_pos (frequency_pos n)
  ordered := by
    intro i j h
    exact pow_lt_pow_left₀ (frequency_strict h) (frequency_pos i).le (by decide)
  unbounded := frequency_poles
  positive := hb
  mass := ht

def prefactor (z : ℂ) : ℂ :=
  (Complex.exp (z * Complex.I) - 1) / (z * Complex.I)

def Regular (z : ℂ) : Prop :=
  z ≠ 0 ∧ ∀ i, ((frequency i : ℂ)^2) ≠ z^2

theorem exp_node (z : ℂ) (hz : Complex.exp (z * Complex.I) = 1) :
    z = 0 ∨ ∃ i, ((frequency i : ℂ)^2) = z^2 := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hz
  have he : z = (n : ℂ) * (2 * Real.pi) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hn]
    ring
  rw [he]
  cases n with
  | ofNat k =>
    cases k with
    | zero => simp
    | succ i =>
      right
      refine ⟨i, ?_⟩
      simp [frequency]
  | negSucc i =>
    right
    refine ⟨i, ?_⟩
    simp [frequency]
    ring

theorem prefactor_ne {z : ℂ} (hz : Regular z) : prefactor z ≠ 0 := by
  have hne : Complex.exp (z * Complex.I) ≠ 1 := by
    intro h
    rcases exp_node _ h with h0 | ⟨i, hi⟩
    · exact hz.1 h0
    · exact hz.2 i hi
  exact div_ne_zero (sub_ne_zero.mpr hne) (mul_ne_zero hz.1 Complex.I_ne_zero)

theorem prefactor_diff {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ prefactor z := by
  have hd := (hasDerivAt_id' z).differentiableAt
  have h := hd.mul_const Complex.I
  exact (h.cexp.sub_const 1).div h (mul_ne_zero hz Complex.I_ne_zero)

end BooleanMixing
