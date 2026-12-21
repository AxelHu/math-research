import CayleyGame.Energy

/-! # A rank-one obstruction at any positive even modulus -/

namespace CayleyGame

variable {I X Q : Type*} [Fintype I]

/-- Unused players can have both arrays identically zero. -/
structure Certificate (L : I → X → Q) (m : ℤ) where
  F : I → Q → ℤ
  H : I → Q → ℤ
  w : X → ℤ
  star : X
  unit : w star = 1
  rank : ∀ x y, m ∣ w x * w y - ∑ i, F i (L i x) * H i (L i y)

namespace Certificate

variable {L : I → X → Q} {m : ℤ} (c : Certificate L m)

def defect (x y : X) := c.w x * c.w y - ∑ i, c.F i (L i x) * c.H i (L i y)

variable [Fintype Q] [DecidableEq Q] {v : List X}
    (h0 : ∀ i q, alternating (delta q) (v.map (L i)) = 0)

include h0 in
lemma local_zero (f : I → Q → ℤ) :
    alternating (fun x => ∑ i, f i (L i x)) v = 0 := by
  rw [alt_sum (fun i x => f i (L i x))]
  exact Finset.sum_eq_zero fun i _ => (alternating_map (f i) (L i) v).symm.trans
    (balanced_all (h0 i) (f i))

include h0 in
lemma first_dvd : m ∣ alternating c.w v := by
  have h := alt_dvd (f := fun x => c.defect x c.star) (fun x => c.rank x c.star) v
  simp only [defect, c.unit, mul_one, alt_sub] at h
  rw [local_zero h0 (fun i q => c.F i q * c.H i (L i c.star)), sub_zero] at h
  exact h

include h0 in
lemma diagonal_eq : alternating (fun x => c.defect x x) v =
    alternating (fun x => c.w x ^ 2) v := by
  unfold defect
  rw [alt_sub, local_zero h0 (fun i q => c.F i q * c.H i q), sub_zero]
  simp only [pow_two]

include h0 in
theorem obstruction (hm : Even m)
    (h2 : ∀ i p q, p ≠ q → m ∣ mixed (delta p) (delta q) (v.map (L i))) :
    2*m ∣ alternating (fun x => c.w x ^ 2) v := by
  have hsq : 2*m ∣ alternating c.w v ^ 2 := by
    rw [pow_two]
    exact mul_dvd_mul ((even_iff_two_dvd.mp hm).trans (c.first_dvd h0)) (c.first_dvd h0)
  have hloc : 2*m ∣ energy (fun x y => ∑ i, c.F i (L i x) * c.H i (L i y)) v := by
    rw [energy_sum (fun i x y => c.F i (L i x) * c.H i (L i y))]
    apply Finset.dvd_sum
    intro i _
    rw [← energy_map (fun p q => c.F i p * c.H i q) (L i)]
    exact energy_local (h0 i) (h2 i) _
  have he : 2*m ∣ energy c.defect v := by
    unfold defect
    rw [energy_sub, energy_square]
    exact dvd_sub hsq hloc
  have hd := energy_dvd (B := c.defect) c.rank v
  rw [c.diagonal_eq h0] at hd
  simpa only [sub_sub_cancel] using dvd_sub he hd

end Certificate
end CayleyGame
