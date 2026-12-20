import DeathKernels.Products
import Mathlib.Tactic.FieldSimp

/-! Any stochastic root, without support or commutation assumptions,
is forced to be a Newton kernel when the diagonal decreases strictly. -/

noncomputable section
namespace DeathKernels

open Finset

variable {P K : Kernel}

/-- A positive immediate descent in each row suffices. -/
theorem lower_of_subdiagonal (hp : Lower P) (hs : Stochastic P)
    (hpos : ∀ n, 0 < P (n+1) n) (hk : Stochastic K) (he : CommutesViaSums P K) :
    Lower K := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have cancel (j : ℕ) (hj : n ≤ j) :
        P n n * K n j = ∑' k, K n k * P k j := by
      rw [← he, hp.tsum_mul]
      unfold mul
      symm
      apply sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_self _))
      intro k hkn hne
      have hk' := mem_range.mp hkn
      rw [ih k (by omega) (show k < j by omega), mul_zero]
    intro j hj
    change n+1 ≤ j at hj
    induction j, hj using Nat.le_induction with
    | base =>
      have hb := (hk.entry_summable hs n n).sum_le_tsum {n,n+1}
        (fun k _ => mul_nonneg (hk.nonneg _ _) (hs.nonneg _ _))
      rw [← cancel n le_rfl, sum_pair (Nat.lt_succ_self n).ne] at hb
      by_contra hn
      have hh := mul_pos (lt_of_le_of_ne (hk.nonneg n (n+1)) (Ne.symm hn)) (hpos n)
      linarith only [hb, hh]
    | succ j hj hprev =>
      have hb := (hk.entry_summable hs n j).sum_le_tsum {j+1}
        (fun k _ => mul_nonneg (hk.nonneg _ _) (hs.nonneg _ _))
      rw [← cancel j (by omega), sum_singleton, hprev, mul_zero] at hb
      by_contra hn
      exact (not_lt.mpr hb) (mul_pos (lt_of_le_of_ne (hk.nonneg n (j+1))
        (Ne.symm hn)) (hpos j))

namespace Rates

variable (R : Rates)

theorem descent {a : ℕ → ℝ} (ha : StrictAnti a) (n : ℕ) :
    0 < R.newton a (n+1) n := by
  rw [R.entry]
  apply mul_pos (R.factor_pos _ _)
  rw [coeff, coeff, coeff, Nat.add_zero]
  exact div_pos (sub_pos.mpr (ha (Nat.lt_succ_self n)))
    (sub_pos.mpr (R.strict (Nat.lt_succ_self n)))

/-- For a strictly decreasing diagonal, an arbitrary stochastic root
is the only possible Newton root, with no extra hypothesis on it. -/
theorem strict_root {a : ℕ → ℝ} (ha : StrictAnti a) (r : ℕ) (S : Kernel) :
    (Stochastic S ∧ walk S r = R.newton a) ↔
      ∃ b : ℕ → ℝ, b 0 = 1 ∧ R.CompletelyMonotone b ∧ b^r = a ∧ S = R.newton b := by
  rw [← R.commuting_root (show (0 : ℝ) < 1 from zero_lt_one)]
  constructor
  · rintro ⟨hs, hr⟩
    have hk : Stochastic (R.newton a) := hr ▸ hs.walk r
    have hc := commutes_root hs hr
    have hl := lower_of_subdiagonal (R.newton_lower a) hk (R.descent ha) hs hc
    have hi : Function.Injective (diag (R.newton a)) := by
      rw [R.newton_diag]
      exact ha.injective
    have hg := commutant_abelian (R.newton_lower a) hi R.lower hl
      (R.commutes_newton a).symm ((via_sums_iff (R.newton_lower a) hl).mp hc)
    have e := (R.classification hl).mp hg
    refine ⟨hs,?_,hr⟩
    exact e.symm ▸ R.newton_commutes (diag S) 1
  · rintro ⟨hs,_,hr⟩
    exact ⟨hs,hr⟩

theorem strict_root_unique {a : ℕ → ℝ} (ha : StrictAnti a)
    {r : ℕ} (hr : 0 < r) {S L : Kernel} (hs : Stochastic S) (hl : Stochastic L)
    (he : walk S r = R.newton a) (hf : walk L r = R.newton a) : S = L := by
  obtain ⟨b,_,hb,hb',rfl⟩ := (R.strict_root ha r _).mp ⟨hs,he⟩
  obtain ⟨c,_,hc,hc',rfl⟩ := (R.strict_root ha r _).mp ⟨hl,hf⟩
  suffices e : b = c from congrArg R.newton e
  funext i
  have hn : 0 ≤ b i := hb i 0
  have hm : 0 ≤ c i := hc i 0
  apply (pow_left_inj₀ hn hm hr.ne').mp
  simpa only [Pi.pow_apply] using congrFun (hb'.trans hc'.symm) i

theorem time_root {r : ℕ} (hr : 0 < r) (t : ℝ) :
    walk (R.transition (t / r)) r = R.transition t := by
  have hn : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [transition, walk_newton, transition]
  apply congrArg R.newton
  funext i
  rw [Pi.pow_apply, multiplier, multiplier, ← Real.exp_nat_mul]
  apply congrArg Real.exp
  field_simp

theorem time_root_iff {t : ℝ} (ht : 0 < t) {r : ℕ} (hr : 0 < r) (S : Kernel) :
    (Stochastic S ∧ walk S r = R.transition t) ↔ S = R.transition (t/r) := by
  have hu := R.transition_stochastic
    (div_nonneg ht.le (Nat.cast_nonneg (α := ℝ) r))
  constructor
  · rintro ⟨hs,he⟩
    have ha : StrictAnti (R.multiplier t) := by
      intro i j hij
      apply Real.exp_lt_exp.mpr
      exact mul_lt_mul_of_pos_right (neg_lt_neg (R.strict hij)) ht
    exact R.strict_root_unique ha hr hs hu he (R.time_root hr t)
  · rintro rfl
    exact ⟨hu, R.time_root hr t⟩

end Rates
end DeathKernels
