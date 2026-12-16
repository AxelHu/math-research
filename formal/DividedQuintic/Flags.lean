import DividedQuintic.Mixed

/-! The two-coordinate cancellation at a double zero. We work directly
with divisibility by powers of t; no discreteness hypothesis is needed. -/

namespace DividedQuintic
variable {R : Type*} [CommRing R] [CharP R 2]

theorem sixteenth_add (a b : R) : (a+b)^16 = a^16+b^16 := by
  simpa [iterateFrobenius_def] using map_add (iterateFrobenius R 2 4) a b

theorem expansion (a c x z b A M : R) (hb : b=a*x+c*z)
    (hA : A=1+x^5+z^5)
    (hM : M=a^8*x^3*(1+x^5)+c^8*(z^8+z^3)) :
    A^2*a^16 + x^4*M^2 = a^16*(1+x^5)^4 +
      z^6*(z^4*a^16+x^4*c^16*(z^5+1)^2) ∧
    A^2*b^16 + M^2 = a^16*(1+x^5)^4*x^6 +
      z^6*(z^4*(a*x)^16 + A^2*c^16*z^10 + c^16*(z^5+1)^2) := by
  have h : (1+x^5)^4 = (1+x^5)^2 * (1+x^10) := by
    have h' : (1+x^5)^2 = 1+x^10 := by rw [sq_add]; ring
    calc
      _ = (1+x^5)^2 * (1+x^5)^2 := by ring
      _ = _ := by rw [h']
  have m : M^2 = (a^8*x^3*(1+x^5))^2 + c^16*z^6*(z^5+1)^2 := by
    rw [hM, sq_add]
    ring
  have j : A^2=(1+x^5)^2+z^10 := by rw [hA,sq_add]; ring
  rw [h, m, j, hb, sixteenth_add]
  constructor <;> ring

theorem axis_contact (a c x z b A M t : R) (s f : ℕ)
    (hb : b=a*x+c*z) (hA : A=1+x^5+z^5)
    (hM : M=a^8*x^3*(1+x^5)+c^8*(z^8+z^3))
    (ha : t^s ∣ a) (hx : t^f ∣ 1+x^5) (hz : t^(6*s+f) ∣ z) :
    t^(16*s+4*f) ∣ A^2*a^16 + x^4*M^2 ∧
    t^(16*s+4*f) ∣ A^2*b^16 + M^2 := by
  have j : t^(16*s+4*f) ∣ a^16*(1+x^5)^4 := by
    rw [pow_add, mul_comm 16 s, mul_comm 4 f, pow_mul, pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd ha _) (pow_dvd_pow_of_dvd hx _)
  have k : t^(16*s+4*f) ∣ z^6 := by
    apply dvd_trans (b := (t^(6*s+f))^6) _ (pow_dvd_pow_of_dvd hz 6)
    rw [← pow_mul]
    exact pow_dvd_pow _ (by omega)
  obtain ⟨e,e'⟩ := expansion a c x z b A M hb hA hM
  rw [e,e']
  exact ⟨dvd_add j (dvd_mul_of_dvd_left k _),
    dvd_add (dvd_mul_of_dvd_left j _) (dvd_mul_of_dvd_left k _)⟩

end DividedQuintic
