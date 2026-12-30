module

public import CommutingLifts.FilteredTrianglesJets
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Simultaneous divisibility over a truncated polynomial ring

Section 2, local part of the independent variables theorem. In a finite jet
ring the factors need not generate pairwise comaximal ideals. It is enough
to require regular constant terms which are relatively prime in the sense
of divisibility. The general version separates the coefficient-ring input
from the lifting procedure.
-/

@[expose] public section

namespace CommutingLifts.FilteredTriangles
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {σ R : Type*} [CommRing R]

theorem cancel_jet {g : MvPolynomial σ R} (hg : IsLeftRegular (constantCoeff g))
    (n : ℕ) : IsLeftRegular (jet n g) := by
  induction n with
  | zero =>
    intro a b _
    obtain ⟨p,rfl⟩ := jet_surj 0 a
    obtain ⟨q,rfl⟩ := jet_surj 0 b
    exact jet_eq.mpr fun _ h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro a b he
    obtain ⟨p,rfl⟩ := jet_surj (n+1) a
    obtain ⟨q,rfl⟩ := jet_surj (n+1) b
    change jet _ g * jet _ p = jet _ g * jet _ q at he
    rw [← map_mul,← map_mul] at he
    have prev := restrict (Nat.le_succ n) he
    rw [map_mul,map_mul] at prev
    have small : p-q ∈ origin σ R ^ n := Ideal.Quotient.eq.mp (ih prev)
    have hz : jet (n+1) (C (constantCoeff g) * (p-q)) = jet (n+1) 0 := by
      rw [← leading (g := g) small,mul_sub,map_sub,he,sub_self,map_zero]
    refine jet_eq.mpr fun d hd => hg ?_
    have h := jet_eq.mp hz d hd
    rw [coeff_C_mul,AddMonoidAlgebra.coeff_sub,sub_apply,mul_sub] at h
    exact sub_eq_zero.mp h

/-- Realize the top-order correction with its actual support. -/
private theorem divide_layer {p : MvPolynomial σ R} {g : MvPolynomial σ R} {n : ℕ}
    (hp : p ∈ origin σ R ^ n)
    (h : ∀ d : σ →₀ ℕ, d.degree < n+1 → constantCoeff g ∣ p.coeff d) :
    jet (n+1) g ∣ jet (n+1) p := by
  let q := fun d (hd : d.degree < n+1) => (h d hd).choose
  let correction := ∑ d ∈ p.support, monomial d (if hd : d.degree < n+1 then q d hd else 0)
  have support : correction ∈ origin σ R ^ n := by
    apply Submodule.sum_mem
    intro d hd
    exact Ideal.pow_le_pow_right
      (le_of_not_gt fun hlt => mem_support_iff.mp hd ((mem_origin_power n p).mp hp _ hlt))
      (monomial_mem_origin d _)
  refine ⟨jet _ correction,?_⟩
  rw [← map_mul,leading support]
  apply jet_eq.mpr
  intro d hd
  rw [coeff_C_mul]
  unfold correction
  rw [coeff_sum]
  by_cases hs : d ∈ p.support
  · rw [sum_eq_single_of_mem d hs,coeff_monomial,ite_eq_left rfl,dite_eq_left hd]
    · exact (h _ hd).choose_spec
    · intro i _ hi
      rw [coeff_monomial,ite_eq_right hi.symm]
  · rw [notMem_support_iff.mp hs,sum_eq_zero,mul_zero]
    intro i hi
    rw [coeff_monomial,ite_eq_right (show d ≠ i by rintro rfl; exact hs hi)]

variable {ι : Type*} [Fintype ι] (g : ι → MvPolynomial σ R)
    (regular : ∀ i, IsLeftRegular (constantCoeff (g i)))
    (meet : ∀ c : R, (∀ i, constantCoeff (g i) ∣ c) → constantCoeff (∏ i, g i) ∣ c)

include regular meet in
private theorem principal_layer {n : ℕ} {p : MvPolynomial σ R}
    (hp : p ∈ origin σ R ^ n)
    (hd : ∀ i, jet (n+1) (g i) ∣ jet (n+1) p) :
    jet (n+1) (∏ i, g i) ∣ jet (n+1) p := by
  refine divide_layer hp fun d he => meet _ fun i => ?_
  obtain ⟨u,hu⟩ := hd i
  obtain ⟨q,rfl⟩ := jet_surj (n+1) u
  rw [← map_mul] at hu
  have hm := restrict (Nat.le_succ n) hu
  rw [jet_zero.mpr hp,map_mul] at hm
  have hq : q ∈ origin σ R ^ n := by
    apply jet_zero.mp
    apply cancel_jet (regular i)
    exact hm.symm.trans (mul_zero _).symm
  rw [leading hq] at hu
  exact ⟨q.coeff d,(jet_eq.mp hu d he).trans (coeff_C_mul ..)⟩

include regular meet in
theorem product_dvd_of_dvd (n : ℕ) (p : MvPolynomial σ R)
    (hd : ∀ i, jet n (g i) ∣ jet n p) :
    jet n (∏ i, g i) ∣ jet n p := by
  induction n with
  | zero =>
    have h : jet 0 p = jet 0 0 := jet_eq.mpr fun _ he => (Nat.not_lt_zero _ he).elim
    rw [h,map_zero]
    exact dvd_zero _
  | succ n ih =>
    let G := ∏ i, g i
    have prev (i) : jet n (g i) ∣ jet n p := by
      obtain ⟨u,hu⟩ := hd i
      obtain ⟨v,rfl⟩ := jet_surj _ u
      rw [← map_mul] at hu
      exact ⟨jet n v,(restrict (Nat.le_succ n) hu).trans (map_mul ..)⟩
    obtain ⟨u,hu⟩ := ih prev
    obtain ⟨q,rfl⟩ := jet_surj _ u
    rw [← map_mul] at hu
    have small : p-G*q ∈ origin σ R ^ n := Ideal.Quotient.eq.mp hu
    have step : jet (n+1) G ∣ jet (n+1) (p-G*q) := by
      apply principal_layer g regular meet small
      intro i
      rw [map_sub,map_mul]
      have hv : jet (n+1) (g i) ∣ jet (n+1) G :=
        map_dvd _ (dvd_prod_of_mem g (mem_univ i))
      exact dvd_sub (hd i) (dvd_mul_of_dvd_left hv _)
    rw [map_sub,map_mul] at step
    exact (dvd_sub_left (dvd_mul_right _ _)).mp step

end
end CommutingLifts.FilteredTriangles
