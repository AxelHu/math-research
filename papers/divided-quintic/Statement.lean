import DividedQuintic

/-! External checkpoints, with the geometric hypotheses exposed. -/

namespace DividedTests

theorem coefficient {O F : Type*} [CommRing O] [IsDomain O] [CommRing F] [CharP F 2]
    (red : O →+* F) (four : (4 : O) ≠ 0)
    (Q C : ℕ → O) (B : ℕ → F)
    (dc : ∀ i, 4*C i = (i+1 : ℕ)*Q (i+1))
    (lift : ∀ i, red (Q (4*i)) = (B i)^4) (j : ℕ) :
    red (C (4*j+3)) = ((j+1 : ℕ)*B (j+1))^4 :=
  DividedQuintic.chart_lane red four Q C B dc lift j

theorem mixed_term {R I : Type*} [CommRing R] [CharP R 2] [Fintype I]
    (S T : I → R) (a b F G M : R)
    (quintic : (∑ i, S i ^ 5) = 0)
    (b₀ : (∑ i, S i ^ 4 * T i) = F*b)
    (A : (∑ i, S i ^ 3 * T i ^ 2) = G^2)
    (m : (∑ i, S i ^ 2 * T i ^ 3) = M) :
    (∑ i, (a*S i^4+b*T i^4)^3*S i^8) =
      b^2*(a*G^8+b*(M^2+(F*a)*(F*b))^2) :=
  DividedQuintic.mixed S T a b F G M quintic b₀ A m

theorem fourth_ratio {F : Type*} [Field F] [CharP F 2]
    {t : F} (L : DividedQuintic.Odd F t)
    {a b j : F} (K : F) (prod : a*b = K^2+t*j^2)
    (hj : j ≠ 0) (theta G V : F) (eqn : theta = j^2*(a*G^8+b*V^2))
    (hg : G ≠ 0) (nt : theta ≠ 0) (x y r s p q : F)
    (lin : theta=r*x+s*y)
    (der : (L.take theta)^2=r*(L.take x)^2+s*(L.take y)^2)
    (wr : x*(L.take y)^2 = y*(L.take x)^2)
    (zero₁ : L.third (b*x) = 0) (zero₂ : L.third (b*y) = 0)
    (col₁ : L.third (a*x) = p) (col₂ : L.third (a*y) = q) :
    x*q^4 = y*p^4 :=
  L.projective K prod hj theta G V eqn hg nt x y r s p q lin der wr zero₁ zero₂ col₁ col₂

theorem double_zero {R : Type*} [CommRing R] [CharP R 2]
    (a c x z b A M t : R) (s f : ℕ)
    (hb : b=a*x+c*z) (hA : A=1+x^5+z^5)
    (hM : M=a^8*x^3*(1+x^5)+c^8*(z^8+z^3))
    (ha : t^s ∣ a) (hx : t^f ∣ 1+x^5) (hz : t^(6*s+f) ∣ z) :
    t^(16*s+4*f) ∣ A^2*a^16 + x^4*M^2 ∧
    t^(16*s+4*f) ∣ A^2*b^16 + M^2 :=
  DividedQuintic.axis_contact a c x z b A M t s f hb hA hM ha hx hz

theorem all_coordinates {I : Type*} [Fintype I]
    {d y g D k c : ℤ} (l C Y : I → ℤ) (ny : 0 ≤ y) (nD : 0 ≤ D)
    (cs : c = 2*d-4*y-2-k) (charges : ∀ i, 6*l i ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-1-k)-D)
    (sc : ∑ i, C i = 4*c) (sy : ∑ i, Y i = 4*y) :
    5*d-4*y-g ≤ 4*d+D :=
  DividedQuintic.no_axes l C Y ny nD cs charges sl sc sy

theorem three_coordinates {I : Type*} [Fintype I]
    {d y g D k c : ℤ} (l f C Y : I → ℤ)
    (ny : 0 ≤ y) (cs : c = 2*d-4*y-2-k) (bound : c ≤ d)
    (charges : ∀ i, 3*(l i+f i) ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-1-k)-D) (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c) (sy : ∑ i, Y i = y) :
    5*d-4*y-g ≤ 4*d+D :=
  DividedQuintic.one_axis l f C Y ny cs bound charges sl sf sc sy

end DividedTests
