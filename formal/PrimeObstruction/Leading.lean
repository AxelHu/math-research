import PrimeObstruction.Divided
import Mathlib.Algebra.Polynomial.Div

/-!
# Leading coefficients by simultaneous divided differences

This avoids using a Vandermonde inverse over a field. In particular the
result applies to integral divisibility and to reduction at a prime.
-/

noncomputable section
namespace PrimeObstruction

open MvPolynomial Finset

private theorem remove_root {A : Type*} [CommRing A] [IsDomain A]
    {t : ℕ} {p : Polynomial A} (ht : p.natDegree = t + 1) (a : A) :
    ∃ q : Polynomial A, q.natDegree = t ∧ q.leadingCoeff = p.leadingCoeff ∧
      ∀ x : A, p.eval x - p.eval a = (x - a) * q.eval x := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at ht
  have hdeg : (Polynomial.X - Polynomial.C a).degree ≤ p.degree := by
    rw [Polynomial.degree_X_sub_C, Polynomial.degree_eq_natDegree hp, ht]
    exact_mod_cast Nat.succ_pos t
  refine ⟨p /ₘ (Polynomial.X - Polynomial.C a), ?_,
    Polynomial.leadingCoeff_divByMonic_of_monic (Polynomial.monic_X_sub_C a) hdeg, ?_⟩
  · rw [Polynomial.natDegree_divByMonic p (Polynomial.monic_X_sub_C a),
      Polynomial.natDegree_X_sub_C, ht]
    omega
  · intro x
    have h := congrArg (Polynomial.eval x)
      (Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C a))
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at h
    exact sub_eq_iff_eq_add.mpr (h.symm.trans (add_comm _ _))

variable {σ τ R : Type*} [DecidableEq σ] [Fintype τ] [CommRing R] [IsDomain R]

theorem divides_leading {t : ℕ} {s : Finset σ} (hs : t < s.card)
    (u : MvPolynomial σ R) (w : τ → MvPolynomial σ R)
    (B : τ → σ → MvPolynomial σ R) (F : σ → MvPolynomial σ R)
    (hc : ∀ h, Compatible s (B h)) (hd : ∀ h, Below s (B h) t)
    (hf : Compatible s F) (p : Polynomial (MvPolynomial σ R))
    (ht : p.natDegree = t)
    (he : ∀ i ∈ s, p.eval (X i) = (∑ h, w h * B h i) + u * F i) :
    u ∣ p.leadingCoeff := by
  induction t generalizing s B F p with
  | zero =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hs
    have h := he a ha
    have hzero (i : τ) : B i a = 0 := by
      by_contra hn
      exact Nat.not_lt_zero _ (hd i a ha hn)
    have hconst : p = Polynomial.C p.leadingCoeff := by
      have h' := Polynomial.eq_C_of_natDegree_le_zero ht.le
      rw [← Polynomial.coeff_natDegree, ht]
      exact h'
    rw [hconst, Polynomial.eval_C] at h
    exact ⟨F a, by simpa only [hzero, mul_zero, sum_const_zero, zero_add] using h⟩
  | succ t ih =>
    obtain ⟨a, ha⟩ := card_pos.mp (Nat.zero_lt_of_lt hs)
    obtain ⟨q, hq, hlead, hdiff⟩ := remove_root ht (X a)
    obtain ⟨G, hG⟩ := hf.factor ha
    obtain ⟨U, hU⟩ := Classical.axiomOfChoice fun h => (hc h).factor ha
    have hl : t < (s.erase a).card := by
      rw [card_erase_of_mem ha]
      omega
    rw [← hlead]
    refine ih hl U G (fun h => (hc h).after_factor (hU h))
      (fun h => (hd h).after_factor ha (hU h)) (hf.after_factor hG) q hq ?_
    intro i hi
    obtain ⟨hia, his⟩ := mem_erase.mp hi
    apply mul_left_cancel₀ (difference_ne_zero (R := R) hia)
    rw [← hdiff, he i his, he a ha, add_sub_add_comm, ← Finset.sum_sub_distrib,
      ← mul_sub, hG i hi, mul_add, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro h _
      rw [← mul_sub, hU h i hi, mul_left_comm]
    · rw [mul_left_comm]

theorem divides_scalar {t : ℕ} {s : Finset σ} (hs : t < s.card)
    (d k : R) (w : τ → MvPolynomial σ R)
    (B : τ → σ → MvPolynomial σ R) (F : σ → MvPolynomial σ R)
    (hc : ∀ h, Compatible s (B h)) (hd : ∀ h, Below s (B h) t)
    (hf : Compatible s F)
    (he : ∀ i ∈ s, C k * X i ^ t = (∑ h, w h * B h i) + C d * F i) :
    d ∣ k := by
  by_cases hk : k = 0
  · rw [hk]
    exact dvd_zero d
  have hck : (C k : MvPolynomial σ R) ≠ 0 := by
    exact (C_injective σ R).ne_iff.mpr hk |>.trans_eq (map_zero C)
  have hdvd := divides_leading hs (C d) w B F hc hd hf
    (Polynomial.C (C k) * Polynomial.X ^ t)
    (Polynomial.natDegree_C_mul_X_pow t _ hck)
    (by simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] using he)
  rw [Polynomial.leadingCoeff_C_mul_X_pow] at hdvd
  obtain ⟨r, hr⟩ := hdvd
  have h := congrArg (MvPolynomial.coeff 0) hr
  rw [coeff_C_mul] at h
  exact ⟨MvPolynomial.coeff 0 r, by simpa using h⟩

end PrimeObstruction
