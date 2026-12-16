import VerticalQuintic.Lanes

/-! Cubic and quartic coefficients of the moving polar chart,
and the locally scaled coefficient after differentiating. -/

namespace VerticalQuintic
variable {R I : Type*} [CommRing R] [CharP R 2] [Fintype I]

theorem fourth_sum (u : I → R) : (∑ i, (u i)^4) = (∑ i, u i)^4 :=
  (map_sum (iterateFrobenius R 2 2) u Finset.univ).symm

theorem polar_coefficients (S T : I → R) (a b F G M : R)
    (quintic : (∑ i, S i ^ 5) = 0)
    (b₀ : (∑ i, S i ^ 4*T i)=F*b)
    (sq : (∑ i, S i ^ 3*T i ^ 2)=G^2)
    (m : (∑ i, S i ^ 2*T i ^ 3)=M)
    (x : R) (ex : x*b=a) :
    (∑ i, (S i^4)^5) = 0 ∧
    (∑ i, (S i^4)^4*T i^4)=(F*b)^4 ∧
    (∑ i, (S i^4)^3*(T i^4)^2)=G^8 ∧
    (∑ i, (S i^4)^4*T i^4)*x^2+(∑ i, (S i^4)^2*(T i^4)^3)=
      (M^2+(F*a)*(F*b))^2 := by
  have h₁ : (∑ i, (S i^4)^5) = 0 := by
    rw [← show (∑ i, (S i^5)^4)=0 from by
      rw [fourth_sum,quintic,zero_pow (by decide)]]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₂ : (∑ i, (S i^4)^4*T i^4)=(F*b)^4 := by
    rw [← b₀, ← fourth_sum]
    simp only [mul_pow]
  have h₃ : (∑ i, (S i^4)^3*(T i^4)^2)=G^8 := by
    rw [show G^8=(G^2)^4 by ring, ← sq, ← fourth_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h₄ : (∑ i, (S i^4)^2*(T i^4)^3)=M^4 := by
    rw [← m, ← fourth_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine ⟨h₁,h₂,h₃,?_⟩
  rw [h₂,h₄,sq_add,← ex]; ring

omit [CharP R 2] in
theorem differential_scalar (j J p r F b : R)
    (hj : j*b^2=J) (hr : p^4=j^4*(F*b)^4*r) :
    (F*J)^4*(j^2*r) = J^2*p^4 := by
  rw [← hj,hr]; ring

end VerticalQuintic
