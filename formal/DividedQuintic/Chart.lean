import DividedQuintic.Mixed

/-! The coefficient chart for the divided derivative. -/

namespace DividedQuintic
variable {O F : Type*} [CommRing O] [IsDomain O] [CommRing F] [CharP F 2]

/-- If 4 C is the derivative of an integral series Q, and Q reduces
to the fourth power of B, the 4j+3 lane of C reduces to the fourth
powers of the coefficients of the derivative of B. No bound on the
valuation of 4 is assumed. -/
theorem chart_lane (reduce : O →+* F) (four : (4 : O) ≠ 0)
    (Q C : ℕ → O) (B : ℕ → F)
    (dc : ∀ i, 4*C i = (i+1 : ℕ)*Q (i+1))
    (lift : ∀ i, reduce (Q (4*i)) = (B i)^4) (j : ℕ) :
    reduce (C (4*j+3)) = ((j+1 : ℕ)*B (j+1))^4 := by
  have e := dc (4*j+3)
  rw [show 4*j+3+1=4*(j+1) by omega, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] at e
  have e' := mul_left_cancel₀ four e
  rw [e',map_mul,map_natCast,lift,mul_pow]
  have h : ((j+1 : ℕ) : F)^4 = (j+1 : ℕ) := by
    simpa only [iterateFrobenius_def, show (2:ℕ)^2=4 by decide] using
      map_natCast (iterateFrobenius F 2 2) (j+1)
  rw [h]

theorem polar (a b da db j G V : F)
    (det : a*db+b*da=j^2) :
    db*(a*G^8+b*V^2)+b*(da*G^8+db*V^2)=j^2*G^8 ∧
    da*(a*G^8+b*V^2)+a*(da*G^8+db*V^2)=j^2*V^2 := by
  constructor
  · calc
      _ = (a*db+b*da)*G^8+(b*db*V^2+b*db*V^2) := by ring
      _ = _ := by rw [det,CharTwo.add_self_eq_zero,add_zero]
  · calc
      _ = (a*db+b*da)*V^2+(a*da*G^8+a*da*G^8) := by ring
      _ = _ := by rw [det,CharTwo.add_self_eq_zero,add_zero]

/-- The contact determinant controls the weighted linear combination
of the two columns once their projective ratio is known. -/
theorem weighted {c d p q r s t : F} (ratio : c*q^4=d*p^4)
    (primitive : ∃ u v, p^4*u+q^4*v=1) (contact : t ∣ r*p+s*q) :
    t^4 ∣ r^4*c+s^4*d := by
  obtain ⟨u,v,h⟩ := primitive
  calc
    t^4 ∣ (r*p+s*q)^4*(u*c+v*d) := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd contact _) _
    _ = (p^4*u+q^4*v)*(r^4*c+s^4*d) := by
      rw [fourth_add]
      have e := congrArg (fun z => (s^4*u-r^4*v)*z) ratio
      dsimp only at e
      calc
        _ = (p^4*u+q^4*v)*(r^4*c+s^4*d) + (s^4*u-r^4*v)*(c*q^4)
              - (s^4*u-r^4*v)*(d*p^4) := by ring
        _ = _ := by rw [e,add_sub_cancel_right]
    _ = _ := by rw [h,one_mul]

end DividedQuintic
