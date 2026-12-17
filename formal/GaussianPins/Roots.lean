import GaussianPins.Mask
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Non-vanishing of every single-step character average
-/
noncomputable section
open Polynomial Complex Real
open scoped FourierTransform
namespace GaussianPins

/-- Prime-power roots cannot have zero sum with the wrong number of terms. -/
lemma sum_ne_zero {m : ℕ} (k : ℕ) (h : ¬ 5 ∣ m) (a : Fin m → ℂ)
    (ha : ∀ i, a i ^ (5^(k+1)) = 1) : (∑ i, a i) ≠ 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let n : ℕ := 5^(k+1)
  have hn : 0 < n := by unfold n; positivity
  letI : NeZero n := ⟨hn.ne'⟩
  let z := Complex.exp (2 * π * I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have he (i : Fin m) : ∃ j, z^j = a i := by
    obtain ⟨j,_,hj⟩ := hz.eq_pow_of_pow_eq_one (ha i)
    exact ⟨j,hj⟩
  choose j hj using he
  let f : ℤ[X] := ∑ i : Fin m, X^(j i)
  intro H
  have h0 : aeval z f = 0 := by simpa [f,hj] using H
  have hd : cyclotomic n ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz hn]
    exact minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn) h0
  have heval := map_dvd (evalRingHom (1:ℤ)) hd
  change (cyclotomic (5^(k+1)) ℤ).eval 1 ∣ f.eval 1 at heval
  rw [eval_one_cyclotomic_prime_pow] at heval
  have hf : f.eval 1 = m := by simp [f,eval_finset_sum]
  rw [hf] at heval
  exact h (by exact_mod_cast heval)

def wave (t : ℝ) : ℂ := 𝐞 (-t)
lemma wave_continuous : Continuous wave :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp continuous_neg)

@[simp] lemma wave_norm (t : ℝ) : ‖wave t‖ = 1 := Circle.norm_coe _
@[simp] lemma wave_zero : wave 0 = 1 := by simp [wave]
lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  rw [wave,wave,wave,neg_add,AddChar.map_add_eq_mul,Circle.coe_mul]

lemma wave_nsmul (s : ℝ) (n : ℕ) : wave s ^ n = wave (n*s) := by
  rw [wave,wave,← Circle.coe_pow,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,mul_neg]

lemma wave_int (z : ℤ) : wave (z:ℝ) = 1 := by
  rw [wave,Real.fourierChar_apply]
  convert Complex.exp_int_mul_two_pi_mul_I (-z) using 2
  push_cast
  ring

lemma wave_lattice {w : ℂ} (hw : lattice w) : wave w.re = 1 := by
  obtain ⟨z,_,h,_⟩ := hw
  exact h.symm ▸ wave_int z

lemma wave_power {b d : ℂ} (hb : lattice b) (hd : lattice d)
    {t : ℕ} (hn : ‖b‖ = 5^t) (j : ℕ) :
    wave (b⁻¹ ^ j * d).re ^ (5^(2*t*j+1)) = 1 := by
  have hl : lattice (star b) := by
    obtain ⟨x,y,hx,hy⟩ := hb
    exact ⟨x,-y,by simpa,by simpa⟩
  have he : (((5:ℝ)^(2*t) : ℝ):ℂ) * b⁻¹ = star b := by
    have hnorm : (5:ℝ)^(2*t) = normSq b := by
      rw [Complex.normSq_eq_norm_sq,hn,mul_comm 2,pow_mul]
    rw [hnorm,← Complex.mul_conj, mul_comm b, mul_assoc, mul_inv_cancel₀, mul_one]
    · rfl
    exact norm_pos_iff.mp (hn.symm ▸ pow_pos (by norm_num : (0:ℝ)<5) t)
  have hf : wave (b⁻¹ ^ j * d).re ^ (5^(2*t*j)) = 1 := by
    rw [wave_nsmul]
    have er (x : ℝ) (z : ℂ) : x*z.re = ((x:ℂ)*z).re := by simp
    rw [er]
    push_cast
    rw [pow_mul,← mul_assoc,← mul_pow]
    push_cast at he
    rw [he]
    exact wave_lattice ((hl.pow j).mul hd)
  rw [pow_succ,pow_mul,hf,one_pow]

end GaussianPins
