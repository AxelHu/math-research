import CutOverlaps.PlaceSelectFieldPrime

/-! Outside a fixed finite interval of primes, every element of a
finitely generated rational subring is integral. Simultaneous
integrality at all primes detects actual rational integers. -/
noncomputable section
open Set Filter
open scoped Classical
namespace CutOverlaps.PlaceSelect.FieldTools
namespace Denominator

theorem integer (x : ℚ) (loc : ∀ p : ℕ, p.Prime → padicNorm p x ≤ 1) :
    ∃ z : ℤ, x = z := by
  have unit : x.den = 1 := by
    by_contra ne
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd ne
    letI : Fact p.Prime := ⟨hp⟩
    have miss : ¬ (p:ℤ) ∣ x.num := by
      intro div
      have hit := Nat.dvd_gcd (Int.natCast_dvd.mp div) dvd
      rw [x.reduced.gcd_eq_one] at hit
      exact hp.not_dvd_one hit
    have norm := congrArg (padicNorm p) x.mul_den_eq_num
    rw [padicNorm.mul,(padicNorm.int_eq_one_iff _).mpr miss] at norm
    have small := (padicNorm.nat_lt_one_iff x.den).mpr dvd
    exact small.not_ge (norm.symm.trans_le (mul_le_of_le_one_left
      (padicNorm.nonneg _) (loc p hp)))
  exact ⟨x.num,by simpa only [unit,Nat.cast_one,mul_one] using x.mul_den_eq_num⟩

theorem outside (S : Set ℚ) (fin : S.Finite) :
    ∃ n : ℕ, ∀ x ∈ Subring.closure S, ∀ p ≥ n, p.Prime → padicNorm p x ≤ 1 := by
  obtain ⟨N,high⟩ := (fin.image Rat.den).bddAbove
  refine ⟨N+1,?_⟩
  intro x hx p hp prime
  letI : Fact p.Prime := ⟨prime⟩
  induction hx using Subring.closure_induction with
  | mem x hx =>
    have no : ¬p ∣ x.den := fun h => (Nat.not_le_of_lt hp)
      ((Nat.le_of_dvd x.den_pos h).trans (high (mem_image_of_mem _ hx)))
    have e := congrArg (padicNorm p) x.mul_den_eq_num
    rw [padicNorm.mul,(padicNorm.nat_eq_one_iff _).mpr no,mul_one] at e
    exact e.trans_le (padicNorm.of_int _)
  | zero => simp
  | one => simp
  | add _ _ _ _ a b => exact padicNorm.nonarchimedean.trans (max_le a b)
  | neg _ _ a => rwa [padicNorm.neg]
  | mul _ _ _ _ a b =>
    rw [padicNorm.mul]
    exact (mul_le_of_le_one_left (padicNorm.nonneg _) a).trans b

end Denominator
end CutOverlaps.PlaceSelect.FieldTools
