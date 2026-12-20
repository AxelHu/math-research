import TwoStrips.Cost
import TwoStrips.Transform
import TwoStrips.Decay

/-!
# The pointwise obstruction on two full strips

Here x is an arbitrary real lift. The modular hypotheses refer to the
filtered scalar z. A denominator D for z need not be reduced.
-/

open Polynomial Real
open scoped Polynomial

namespace TwoStrips
noncomputable section

variable {r k a b D m n L : ℕ} {U V : ℤ} {p : ℤ[X]}
variable {x z : ℝ} {X : GridValues}

def stripWidth (a : ℕ) (w : ℝ) : ℕ := ⌈20*w/scale a⌉₊

theorem basic_height (ha : 2 ≤ a) (hp : p ≠ 0) :
    coeffMass p.natDegree 1 p ≤ exp (2*weight a p) := by
  have hm := int_mahler_lower hp
  have hA := scale_ge_one ha
  have h₂ : 2 ≤ exp (2*scale a) := by
    have h := Real.exp_le_exp.mpr (by linarith : 1 ≤ 2*scale a)
    linarith [Real.exp_one_gt_two]
  apply (coeff_mass_bound rfl).trans
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) h₂ p.natDegree) (by linarith))
  rw [← Real.exp_nat_mul, ← Real.exp_log (by linarith : 0 < (complexPoly p).mahlerMeasure),
    ← Real.exp_add, Real.exp_le_exp]
  unfold weight
  linarith [Real.log_nonneg hm]

theorem positive_degree (h : LeastRelation a b U p) (hb : 2 ≤ b)
    (hp : p.IsPrimitive) : 0 < p.natDegree := by
  by_contra! hd
  have he := eq_C_of_natDegree_le_zero hd
  have hunit := (isPrimitive_iff_isUnit_of_C_dvd.mp hp) (p.coeff 0) (dvd_of_eq he.symm)
  have hdiv := h.divides
  rw [he, eval_C] at hdiv
  have hu := isUnit_of_dvd_unit hdiv hunit
  rw [Int.isUnit_iff] at hu
  omega

theorem min_window (ha : 2 ≤ a) (hp : p ≠ 0) (hw : 0 < weight a p)
    (ht : scale a ≤ log (2*(b : ℝ)))
    (hcost : weight a p ^ 2 ≤ 64*log (2*(b : ℝ))*scale a)
    (hm : m = stripWidth a (weight a p))
    (hL : L = windowLength (log (2*(b : ℝ))) (weight a p)) :
    0 < m ∧ 20*weight a p ≤ (m : ℝ)*scale a ∧ 2*p.natDegree ≤ m ∧
    0 < L ∧ p.natDegree+p.natDegree ≤ L := by
  have hA := scale_ge_one ha
  have hA₀ : 0 < scale a := by linarith
  have ht₀ : 0 < log (2*(b : ℝ)) := by linarith
  have hm' : 20*weight a p ≤ (m : ℝ)*scale a := by
    rw [hm]
    exact (div_le_iff₀ hA₀).mp (Nat.le_ceil _)
  have hrw : (p.natDegree : ℝ)*scale a ≤ weight a p :=
    le_add_of_nonneg_right (Real.log_nonneg (int_mahler_lower hp))
  have hL' : 0 < L := by rw [hL]; exact Nat.ceil_pos.mpr (by positivity)
  refine ⟨by rw [hm]; exact Nat.ceil_pos.mpr (by positivity), hm', ?_, hL', ?_⟩
  · have hh : 2*(p.natDegree : ℝ) ≤ m := by
      apply le_of_mul_le_mul_right _ hA₀
      linarith
    exact_mod_cast hh
  · rcases Nat.eq_zero_or_pos p.natDegree with h|h
    · omega
    · rw [hL]
      exact (window_geometry h hA ht hrw hcost).1

theorem no_good_strips (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hUV : (a : ℤ)*U = 1+V) (hU : IsCoprime (b : ℤ) U)
    (hcrit : a = 2 → IsCoprime (b : ℤ) (U-1))
    (ht : scale a ≤ log (2*(b : ℝ)))
    (h : LeastRelation a b U p)
    (hcost : weight a p ^ 2 ≤ 64*log (2*(b : ℝ))*scale a)
    (hm : m = stripWidth a (weight a p))
    (hL : L = windowLength (log (2*(b : ℝ))) (weight a p))
    (hn : m ≤ n) (hn' : n ≤ m+1)
    (hx : Lifts U V x X)
    (hz : z = (liftMultiplier a U : ℝ)^n * x)
    (hD : 0 < D) (hDb : D ≤ 4*b^2) (hd : IntegralReal (D*z))
    (hunit : ∀ t : ℤ, IntegralReal ((t : ℝ)*z) → (b : ℤ) ∣ t)
    (hpz : IntegralReal (((p.eval U : ℤ) : ℝ)*z)) :
    ¬ GoodStrips a L m X := by
  intro hg
  have hA := scale_ge_one ha
  have hw : 0 < weight a p := by linarith [least_weight_lower ha hb ht h]
  obtain ⟨hm₀,hwm,hrm,hL₀,hLr⟩ := min_window ha h.ne hw ht hcost hm hL
  have hwn := hwm.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hn : (m : ℝ) ≤ n) (by linarith))
  let Z := filtered a X n
  have hreps : Lifts U V z Z := by rw [hz]; exact hx.filtered a n
  have h₁ : Represents U z (fun i => Z i 0) := by
    intro i
    simpa using hreps i 0
  have h₂ : Represents V z (fun j => Z 0 j) := by
    intro j
    simpa using hreps 0 j
  let r := p.natDegree
  let k := L+1-(r+r)
  have hk : 0 < k := by unfold k r; omega
  have he : L+1 = r+r+k := by unfold k r; omega
  have h₁b : ∀ i < r+r+k-1, |Z i 0| ≤ exp (-6*weight a p) := by
    intro i hi
    exact filtered_small ha hUV hx hw hwn (hg.axis hn' hm₀ (by omega)).1
  have h₂b : ∀ i < r+r+k-1, |Z 0 i| ≤ exp (-6*weight a p) := by
    intro i hi
    exact filtered_small ha hUV hx hw hwn (hg.axis hn' hm₀ (by omega)).2
  have hpz' : IntegralReal (((1 : ℤ) : ℝ) * ((p.eval U : ℤ) : ℝ)*z) := by simpa using hpz
  have hrec := h₁.recurrence hw le_rfl h₁b (by decide : (1 : ℤ) ≠ 0)
    (basic_height ha h.ne) hpz'
  have hp : p.IsPrimitive := h.primitive h₁ hunit (hrec 0 (by omega))
  have hr := positive_degree h hb hp
  have hh := h.head ha h₁ hunit hr hk hD hd hp rfl hrec
  have hv := vertical_head (by omega : 0 < a)
    (fun _ _ hij => hg.heat ha hUV hx hn' hrm hij) hh
  obtain ⟨s,q,hs,hq,hcomp⟩ := transformed_primitive (by omega : 0 < a) h.ne
  have hrel := hcomp.primitive_part (by omega) hs
  have hqd := related_degree (by omega) hp hrel
  have hmass := common_height ha hp rfl hcomp
  have he' : windowLength (log (2*(b : ℝ))) (weight a p)+1 = r+r+k := hL ▸ he
  apply no_long_pair ha hr hD hDb ht hp hq rfl hrel
    (h.eval_ne ha (by simpa using hU : IsCoprime (b : ℤ) (U-0)))
    (fun h₂' => h.eval_ne ha (hcrit h₂')) hcost he'
  · exact h₁.axis hw le_rfl hd h₁b (by decide : (1 : ℤ) ≠ 0) hmass.1 hpz' hh
  · exact h₂.axis hw hqd.le hd h₂b hs hmass.2 (hcomp.integral hUV hpz) hv

end
end TwoStrips
