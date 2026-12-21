import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Order.IntermediateValue

/-!
For a set of angles reflected about π, the roots on the circle occur
in conjugate pairs with at most one real root. We use the ratio P(1)/P(y)
so positivity follows without computing the constant term.
-/

noncomputable section
open Set Real
open scoped ComplexConjugate

namespace TrigonometricGaps.Mellin

def root (s : ℝ) : ℂ := Complex.exp (s * Complex.I)

structure Symmetric (B : Finset ℝ) : Prop where
  ne : B.Nonempty
  bounds : ∀ s ∈ B, 0 < s ∧ s < 2 * π
  flip : ∀ s ∈ B, 2 * π - s ∈ B

variable {B : Finset ℝ} {s t : ℝ}

theorem root_inj (hs : s ∈ Ico 0 (2*π)) (ht : t ∈ Ico 0 (2*π))
    (h : root s = root t) : s = t := by
  have he : Complex.exp (((s - t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub]
    change root s / root t = 1
    rw [h, div_self (show root t ≠ 0 from Complex.exp_ne_zero _)]
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp he
  have hn' : s - t = (n : ℝ) * (2*π) := by
    have hi := congrArg Complex.im hn
    simpa [Complex.mul_im] using hi
  rcases lt_trichotomy n 0 with hneg | rfl | hpos
  · have hl : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [hs.1, ht.2, mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*π)]
  · simp at hn'
    exact sub_eq_zero.mp hn'
  · have hl : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [ht.1, hs.2, mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 2*π)]

@[simp] theorem root_norm (s : ℝ) : ‖root s‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I s

theorem root_conj (s : ℝ) : conj (root s) = root (2*π - s) := by
  unfold root
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, mul_neg, Complex.exp_neg, one_div]

theorem Symmetric.root_ne (hB : Symmetric B) (hs : s ∈ B) (u : ℝ) :
    (exp u : ℂ) ≠ root s := by
  intro he
  have hu : exp u = 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)] using
      congrArg norm he
  have hz : root s = root 0 := by rw [← he, hu]; simp [root]
  obtain ⟨hp,hq⟩ := hB.bounds _ hs
  exact hp.ne' (root_inj ⟨hp.le,hq⟩ ⟨le_rfl, by positivity⟩ hz)

def den (B : Finset ℝ) (u : ℝ) : ℂ :=
  ∏ s ∈ B, ((exp u : ℂ) - root s)

theorem Symmetric.den_ne (hB : Symmetric B) (u : ℝ) : den B u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hs => sub_ne_zero.mpr (hB.root_ne hs u)

theorem Symmetric.den_real (hB : Symmetric B) (u : ℝ) : conj (den B u) = den B u := by
  rw [den, map_prod]
  refine Finset.prod_bij' (fun s _ => 2*π-s) (fun s _ => 2*π-s) hB.flip hB.flip
    (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _) ?_
  intro s _
  rw [map_sub, Complex.conj_ofReal, root_conj]

def ratio (B : Finset ℝ) (u : ℝ) : ℝ := (den B 0 / den B u).re

theorem Symmetric.ratio_eq (hB : Symmetric B) (u : ℝ) :
    (ratio B u : ℂ) = den B 0 / den B u := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀, hB.den_real, hB.den_real]

theorem Symmetric.ratio_cont (hB : Symmetric B) : Continuous (ratio B) := by
  have hd : Continuous (den B) := by unfold den; fun_prop
  exact Complex.continuous_re.comp (continuous_const.div hd hB.den_ne)

theorem Symmetric.ratio_pos (hB : Symmetric B) (u : ℝ) : 0 < ratio B u := by
  by_contra! hn
  have eq : ratio B 0 = 1 := by simp [ratio, div_self (hB.den_ne 0)]
  obtain ⟨v,hv⟩ := intermediate_value_univ u 0 hB.ratio_cont
    (show 0 ∈ Icc (ratio B u) (ratio B 0) from ⟨hn, by rw [eq]; exact zero_le_one⟩)
  have he := hB.ratio_eq v
  rw [hv, Complex.ofReal_zero] at he
  exact div_ne_zero (hB.den_ne 0) (hB.den_ne v) he.symm

end TrigonometricGaps.Mellin
