import SidonTransfer.Exponents
import Mathlib.Data.Nat.Choose.Factorization

/-! The prime specialization of Corollary 1.2. An elementary binomial
coefficient estimate supplies the required nearly full count; no prime
number theorem, RH, or external numerical input is needed. -/
noncomputable section
open Real Filter Topology Set
namespace SidonTransfer.Exponents
open Density Transfer

def primeInts : Set ℤ := {p | 0 < p ∧ p.toNat.Prime}

lemma primes_positive : positiveSet primeInts := fun _ h => h.1

private theorem central_le (n : ℕ) (hn : 0 < n) :
    n.centralBinom ≤ (2*n)^((initial primeInts (2*n)).card) := by
  classical
  let P := (Finset.range (2*n+1)).filter Nat.Prime
  let f := fun p => p ^ n.centralBinom.factorization p
  have hf : (∏ p ∈ P, f p) = n.centralBinom := by
    dsimp [P]
    rw [Finset.prod_filter_of_ne (fun p _ h => by
      by_contra! he
      exact h (by simp [f,Nat.factorization_eq_zero_of_not_prime _ he]))]
    exact Nat.prod_pow_factorization_choose (2*n) n (by omega)
  have hcard : P.card ≤ (initial primeInts (2*n)).card := by
    refine Finset.card_le_card_of_injOn (s:=P) (t:=initial primeInts (2*n)) (fun p => (p:ℤ)) ?_ ?_
    · intro p hp
      have ⟨hpr, hpP⟩ := Finset.mem_filter.mp hp
      have hb := Finset.mem_range.mp hpr
      have hpos := hpP.pos
      change (p:ℤ) ∈ initial primeInts (2*n)
      exact mem_prefix.mpr ⟨by omega,by omega,by simpa [primeInts,hpP] using hpos⟩
    · intro a _ b _ h; change (a:ℤ)=(b:ℤ) at h; exact_mod_cast h
  calc
    n.centralBinom = ∏ p ∈ P, f p := hf.symm
    _ ≤ ∏ _p ∈ P, 2*n := Finset.prod_le_prod' fun p _ =>
      Nat.pow_factorization_choose_le (by omega : 0<2*n)
    _ = (2*n)^P.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by omega : 1≤2*n) hcard

lemma prime_count_estimate : ∀ᶠ x : ℝ in atTop,
    (log 4/8)*x ≤ (counting primeInts x:ℝ)*log x := by
  filter_upwards [eventually_ge_atTop (4:ℝ)] with x hx
  let n := ⌊x/2⌋₊
  have hx0 : 0≤x := by linarith
  have nlo := Nat.lt_floor_add_one (x/2)
  have nupper := Nat.floor_le (show 0≤x/2 by positivity)
  change x/2 < (n:ℝ)+1 at nlo
  change (n:ℝ) ≤ x/2 at nupper
  have hnR : 0<(n:ℝ) := by linarith
  have hn : 0<n := by exact_mod_cast hnR
  have pcpos : 1 ≤ counting primeInts x := by
    have htwo : (2:ℤ)∈initial primeInts ⌊x⌋₊ := by
      refine mem_prefix.mpr ⟨by decide,?_,show 0<(2:ℤ) ∧ Nat.Prime ((2:ℤ).toNat) from by decide⟩
      exact_mod_cast Nat.le_floor (by linarith : (2:ℝ)≤x)
    exact Finset.card_pos.mpr ⟨2,htwo⟩
  have M : 2*n ≤ ⌊x⌋₊ := Nat.le_floor (by push_cast; linarith)
  have sm := Finset.card_le_card (initial_mono primeInts M)
  let m := counting primeInts x
  have mulbin := Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have cbin := central_le n hn
  have h : 4^n ≤ (2*n)*(2*n)^m := by
    apply mulbin.trans
    apply Nat.mul_le_mul_left
    exact cbin.trans (pow_le_pow_right₀ (by omega : 1≤2*n) sm)
  have hR : (4:ℝ)^n ≤ (2*(n:ℝ))*(2*(n:ℝ))^m := by exact_mod_cast h
  have hl := log_le_log (show 0<(4:ℝ)^n by positivity) hR
  rw [log_pow,log_mul (by positivity) (by positivity),log_pow] at hl
  have hl4 : 0 < log 4 := log_pos (by norm_num)
  have nbound : x/4≤(n:ℝ) := by linarith
  have logx0 : 0≤log x := log_nonneg (by linarith)
  have lm := mul_le_mul_of_nonneg_left (log_le_log (show 0<2*(n:ℝ) by positivity)
    (show 2*(n:ℝ)≤x by linarith)) (show 0≤(m:ℝ)+1 by positivity)
  have hem : log (2*(n:ℝ))+(m:ℝ)*log (2*n) =
      ((m:ℝ)+1)*log (2*(n:ℝ)) := by ring
  rw [hem] at hl
  have hmp : 1 ≤ (m:ℝ) := by exact_mod_cast pcpos
  have last := mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ 2*m by linarith) logx0
  have first := mul_le_mul_of_nonneg_right nbound hl4.le
  change (log 4 / 8)*x ≤ (m:ℝ)*log x
  linarith [first, hl, lm, last]

theorem prime_nearFull : nearFull primeInts := by
  intro a ha
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  have small := (isLittleO_log_rpow_atTop (r:=1-a) (by linarith)).def (show 0 < log 4/8 by positivity)
  filter_upwards [small,prime_count_estimate,eventually_gt_atTop (1:ℝ)] with x h hc hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs, abs_of_pos (log_pos hx), abs_of_nonneg (by positivity)] at h
  apply (mul_le_mul_iff_left₀ (log_pos hx)).1
  calc
    x^a*log x ≤ x^a*(log 4/8*x^(1-a)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (log 4/8)*x := by
      rw [show x^a*(log 4/8*x^(1-a))=(log 4/8)*(x^a*x^(1-a)) by ring, ←rpow_add hx0]
      simp
    _ ≤ _ := hc

theorem prime_attained_eq : attained primeInts = attained {z | 0<z} :=
  attained_eq primes_positive (unbounded_of_nearFull prime_nearFull) prime_nearFull

theorem prime_half_attainment : (1/2:ℝ) ∈ attained primeInts ↔ (1/2:ℝ) ∈ attained {z | 0<z} :=
  half_attainment primes_positive prime_nearFull

end SidonTransfer.Exponents
