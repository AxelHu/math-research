module
public import CommutingLifts.CollisionsRectTail

/-!
# A zero-one formula for the product of two rectangular Schur polynomials
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Collisions

open Cumulants Cumulants.Alternant
open Finset Equiv Matrix MvPolynomial
open scoped Classical

namespace Rect

variable {n b c d r : ℕ} {R : Type*} [CommRing R]


variable {a : ℕ}

def certify (b r a : ℕ) (z : Fin (b+r) → ℕ) (u : Shape d c) :=
  increased (a+r) (crop b u) = front b r z ∧ crop r (flipShape u) = tail b r z

theorem unique_profile {z : Fin (b+r) → ℕ} {u v : Shape d c}
    (hu : u ∈ parts d c b r) (hv : v ∈ parts d c b r)
    (h1 : certify b r a z u) (h2 : certify b r a z v) : u = v := by
  have he := h1.1.trans h2.1.symm
  apply determined (mem_filter.mp hu).2.1.2 (mem_filter.mp hv).2.1.2
  exact funext fun i => Nat.add_left_cancel (congrFun he i)

theorem multiplicity (h : c ≤ a) {z : Fin (b+r) → ℕ} (hz : Antitone z) :
    schurCoeff z (poly b a (b+r) * poly d c (b+r)) =
      ∑ u ∈ parts d c b r, if certify b r a z u then 1 else 0 := by
  rw [truncate h hz,rect_block,poly,complement_sum,Finset.mul_sum,MvPolynomial.coeff_sum]
  refine sum_congr rfl fun u hu => ?_
  have hm := (mem_filter.mp hu).2
  rw [column,← in_variables,← in_variables]
  have hp : Antitone (increased (a+r) (crop b u)) :=
    fun _ _ hi => Nat.add_le_add_left (crop_mono u hm.1.1 hi) _
  rw [← joint,joint_minor hz hp (crop_mono _ hm.2.1)]
  exact if_congr Iff.rfl rfl rfl

theorem multiplicity_formula (h : c ≤ a) {z : Fin (b+r) → ℕ} (hz : Antitone z) :
    schurCoeff z (poly b a (b+r) * poly d c (b+r)) =
      if ∃ u ∈ parts d c b r, certify b r a z u then 1 else 0 := by
  rw [multiplicity h hz]
  split
  · rename_i he
    obtain ⟨u,hu,hs⟩ := he
    rw [sum_eq_single_of_mem u hu,ite_eq_left hs]
    exact fun v hv hne => ite_eq_right (fun he => hne (unique_profile hv hu he hs))
  · rename_i he
    exact sum_eq_zero fun v hv => ite_eq_right fun h => he ⟨v,hv,h⟩

theorem two_values (h : c ≤ a) (ha : 0 < a) {z : Fin n → ℕ} (hz : Antitone z) :
    schurCoeff z (poly b a n * poly d c n) = 0 ∨
    schurCoeff z (poly b a n * poly d c n) = 1 := by
  by_cases hb : b ≤ n
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hb
    rw [multiplicity_formula h hz]
    split <;> simp
  · have he : poly b a n = 0 := (poly_zero (lt_of_not_ge hb)).resolve_right ha.ne'
    simp [he,schurCoeff]

/-- Multiplicity-freeness for two rectangles, without a bound on the
aspect ratios, relative positions or the alphabet. -/
theorem rectangles (b d : ℕ) (ha : 0 < a) (hc : 0 < c)
    {z : Fin n → ℕ} (hz : Antitone z) :
    schurCoeff z (poly b a n * poly d c n) ≤ 1 := by
  rcases le_total c a with h|h
  · exact (two_values (b := b) (d := d) h ha hz).elim (fun e => e.trans_le zero_le_one) Eq.le
  · rw [mul_comm]
    exact (two_values (b := d) (d := b) h hc hz).elim (fun e => e.trans_le zero_le_one) Eq.le

end Rect

end Collisions

end
end CommutingLifts
