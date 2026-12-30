module
public import Splitting.Weights

/-!
# Weighted morphisms over the original coefficient ring
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


namespace Lift
open Matrix Finset

variable {I J R k : Type*} [CommRing R] [CommRing k]

/-- A generator at height `s` with exponent `j` goes into the generator
at height `t` with exponent `i`. Large height drops are invisible. -/
lemma weighted_dvd (p x : R) {i j s t e : ℕ} (hi : i ≤ e)
    (hd : s < t + e → p ^ (t + i - (s + j)) ∣ x) :
    p ^ i ∣ (p ^ (s-t) * x) * p ^ j := by
  by_cases h : s < t + e
  · obtain ⟨w,hw⟩ := hd h
    rw [hw]
    have he : i ≤ (s-t) + (t+i-(s+j)) + j := by omega
    refine (pow_dvd_pow p he).trans ?_
    rw [pow_add, pow_add]
    exact ⟨w, by ac_rfl⟩
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _) _

variable [Fintype I] [Fintype J] {P : System I R} {Q : System J R}
  {ρ : Reduction R k} {X Y : Matrix I J k} {Z A B : Matrix I J R} {n : ℕ}

variable [DecidableEq I] [DecidableEq J]

/-- The same pair of transition matrices works at every precision from
two to five. The exponent hypothesis is on the output row. The two exceptional matrices must split over the
integral ring. -/
theorem weighted_lift (ρ : Reduction R k) (hp : P.SplitSpecial) (hq : Q.SplitSpecial)
    {e : ℕ} (he : 2 ≤ e) (hb : ∀ i, P.b i ≤ e) (g : Graded P Q ρ.π e X Y) :
    ∃ A B : Matrix I J R, A.map ρ.π = X ∧ B.map ρ.π = Y ∧
      Down P Q A ∧ Down P Q B ∧
      (∀ i j, ρ.p ^ P.a i ∣ weighted P Q ρ.p A i j * ρ.p ^ Q.a j) ∧
      (∀ i j, ρ.p ^ P.b i ∣ weighted P Q ρ.p B i j * ρ.p ^ Q.b j) ∧
      (∀ i j, ρ.p ^ e ∣ (weighted P Q ρ.p A * Q.transition ρ.p -
        P.transition ρ.p * weighted P Q ρ.p B) i j) := by
  obtain ⟨Z,A,B,s⟩ := lift_all ρ hp hq he g
  refine ⟨A, B, s.redA, s.redB, s.downA, s.downB, ?_, ?_, ?_⟩
  · intro i j
    exact weighted_dvd ρ.p (A i j) (s := Q.h j) (t := P.h i)
      ((P.ab i).trans (hb i)) (s.left i j)
  · intro i j
    exact weighted_dvd ρ.p (B i j) (s := Q.h j) (t := P.h i)
      (hb i) (s.right i j)
  · intro i j
    rw [weighted_defect _ s.downA s.downB i j]
    by_cases hh : Q.h j < P.h i + e
    · rw [s.compatible i j hh, sub_self, mul_zero]
      exact dvd_zero _
    · exact dvd_mul_of_dvd_left (pow_dvd_pow ρ.p (by omega)) _

end Lift

end
end PhasePrices.Splitting
