import EntropySecondOrder.Transfer
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The Riccati inequality from one finite difference

The constant and first split columns already suffice. In particular we
do not exchange a spatial derivative of a ratio with an integral.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped RealInnerProductSpace Topology
open EntropyIncrements.Gauss EntropyIncrements.Gauss.Chaos

namespace EntropySecondOrder
open Normal Modes

open EntropyIncrements.Gauss.Correlated

def stepPair (u : ℝ) (hu : 0 ≤ u) : Pair where
  ρ := exp (-u)
  τ := √(1-exp (-u)^2)
  left := (exp_pos _).le
  right := sqrt_nonneg _
  unit := by
    have he : exp (-u) ^ 2 ≤ 1 := pow_le_one₀ (exp_pos _).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr hu))
    rw [Real.sq_sqrt (sub_nonneg.mpr he)]
    ring

theorem right_comparison {f g : ℝ → ℝ} {a b : ℝ} (df : HasDerivAt f a 0)
    (dg : HasDerivAt g b 0) (h0 : f 0 = g 0) (h : ∀ u, 0 ≤ u → f u ≤ g u) : a ≤ b := by
  apply le_of_tendsto_of_tendsto
    (hasDerivAt_iff_tendsto_slope_left_right.mp df).2
    (hasDerivAt_iff_tendsto_slope_left_right.mp dg).2
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  rw [slope_def_field,slope_def_field,h0]
  exact div_le_div_of_nonneg_right (sub_le_sub (h x hp.le) le_rfl) (sub_nonneg.mpr hp.le)

namespace Modes
variable {d : ℕ}

def secant (v b : V d) (u : ℝ) :=
    2 * (∑ i : I d, v i * (exp (-u)^(degree i) * b i)) - ⟪v,b⟫ +
      (∑ i : I d, ((i.val:ℝ)+1) * (1-exp (-u)^2) * (exp (-u)^2)^i.val * (b i)^2)

theorem secant_zero (v b : V d) : secant v b 0 = ⟪v,b⟫ := by
  simp [secant,dot]
  ring

theorem secant_deriv (v b : V d) :
    HasDerivAt (secant v b) (-2 * ⟪number d v,b⟫ + 2 * ⟪number d b,b⟫) 0 := by
  have he : HasDerivAt (fun t : ℝ => exp (-t)) (-1) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).neg.exp
  have d₁ (i : I d) : HasDerivAt (fun u : ℝ => v i * (exp (-u)^(degree i) * b i))
      (-(number d v i * b i)) 0 := by
    convert (((he.fun_pow (degree i)).mul_const (b i)).const_mul (v i)) using 1
    rw [number_apply]
    simp only [neg_zero,exp_zero,one_pow]
    ring
  have d₂ (i : I d) : HasDerivAt
      (fun u : ℝ => ((i.val:ℝ)+1) * (1-exp (-u)^2) * (exp (-u)^2)^i.val * (b i)^2)
      (2 * (number d b i * b i)) 0 := by
    have hp := he.fun_pow 2
    convert ((((hp.const_sub 1).const_mul ((i.val:ℝ)+1)).mul
      (hp.fun_pow i.val)).mul_const (b i ^ 2)) using 1
    rw [number_apply,degree]
    simp only [neg_zero,exp_zero,one_pow,Nat.cast_succ]
    ring
  have dp := (HasDerivAt.fun_sum (u := univ) fun i _ => d₁ i)
  have dq := (HasDerivAt.fun_sum (u := univ) fun i _ => d₂ i)
  convert (((dp.const_mul 2).sub_const ⟪v,b⟫).add dq) using 1
  rw [dot,dot,sum_neg_distrib,← mul_sum]
  ring

end Modes

variable {Ω : Type*} [Fintype Ω] {S : Signal Ω}

def Coherent (T : ℝ → Table S) :=
  ∀ t u (hu : 0 ≤ u), (T t).Transfer (T (t+u)) (stepPair u hu)

theorem Coherent.riccati {T : ℝ → Table S} (h : Coherent T) {t : ℝ} {d : ℕ}
    {dK : V d →L[ℝ] V d} (hd : HasDerivAt (fun x => (T x).K d) dK t) :
    (frame d).Riccati ((T t).K d) dK := by
  intro v
  have hp : HasDerivAt (fun u => (T (t+u)).K d) dK 0 := by
    have h' : HasDerivAt (fun x => (T x).K d) dK (t+0) := by simpa using hd
    simpa only [smul_eq_mul,one_smul] using
      h'.scomp (0:ℝ) ((hasDerivAt_id' (0:ℝ)).const_add t)
  have hq : HasDerivAt (fun u => ⟪v,(T (t+u)).K d v⟫) ⟪v,dK v⟫ 0 := by
    simpa only [map_zero,add_zero,inner_zero_left,zero_add] using
      (hasDerivAt_const (0:ℝ) v).inner ℝ (hp.clm_apply (hasDerivAt_const (0:ℝ) v))
  exact right_comparison (secant_deriv v ((T t).K d v)) hq
    (by rw [secant_zero,add_zero]) (fun u hu => (h t u hu).increment v)

end EntropySecondOrder
