import VerticalQuintic

/-! External checkpoints. Geometry, existence of the chart and the
valuation-ring model, and the local contact classification are not assumed
to have been formalized. -/
namespace VerticalChecks

theorem high_order (j r : ℕ) :
    4 ∣ Nat.choose (4*2^r*j) (2^r) ∧
    Nat.choose (4*2^r*j) (2^r) / 4 ≡ j [MOD 2] :=
  VerticalQuintic.divided_binomial j r

theorem primitive {R I J : Type*} [CommRing R] [Fintype I] [Fintype J] (L K A E : R)
    (b : I → R) (p : J → R) (T : J → R)
    (hb : ∃ c : I → R, ∑ i, c i * b i = 1)
    (hp : ∃ c : J → R, ∑ j, c j * p j = 1)
    (eq : ∀ i j, A^4*E*p j*b i = L*K*b i*T j) :
    L*K ∣ A^4*E :=
  VerticalQuintic.compare_factors L K A E b p T hb hp eq

open VerticalQuintic in
theorem small_order {R k : Type*} [CommRing R] [CharP R 2] [CommRing k]
    {t : R} (L : Lane R t) (π : R →+* k)
    (x j r₀ r₂ η c d f g p : R)
    (hx : x ∈ L.E) (hj : j ∈ L.E) (hr : r₀ ∈ L.D) (hs : r₂ ∈ L.D)
    (he : η ∈ L.D) (hc : c ∈ L.D) (hd : d ∈ L.D) (hf : f ∈ L.D) (hg : g ∈ L.D)
    (thick : ∀ z, η^3*z = 0 ↔ π z = 0)
    (small : π c = 0) (uj : IsUnit j) (uf : IsUnit (c*x^2+f))
    (one : L.take (j*H c d f g (x+η*t*j)*(r₀+t^2*r₂)) = 0)
    (two : L.take ((x+η*t*j)*(j*H c d f g (x+η*t*j)*(r₀+t^2*r₂))) = η^3*p^4) :
    η*r₂ = 0 ∧ (π p)^4 = (π j)^4*π d*π r₀ :=
  L.extract π x j r₀ r₂ η c d f g p hx hj hr hs he hc hd hf hg thick small uj uf one two

theorem contact (l f j k u z G V phi : ℤ)
    (fu : 0 ≤ u) (fk : 0 ≤ 2*k+u) (wl : l=j-2*k-u) (ct : z=f+j-k)
    (a : 4*z ≤ j+2*u+phi)
    (b : 4*z ≤ 2*j+2*u+min (8*G) (2*V)) :
    l+f ≤ z ∧ l+2*f ≤ 4*G ∧ l+2*f ≤ V ∧ 3*l+4*f ≤ phi :=
  VerticalQuintic.signed l f j k u z G V phi fu fk wl ct a b

theorem four_entries {I : Type*} [Fintype I] {d y g D k c a : ℤ}
    (l C Y : I → ℤ)
    (ny : 0 ≤ y) (nD : 0 ≤ D) (ha : 0 < a)
    (cs : c=2*d-4*y-2*a-k)
    (charges : ∀ i, 6*l i ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-a-k)-D)
    (sc : ∑ i, C i = 4*c) (sy : ∑ i, Y i = 4*y) :
    5*d-4*y-g ≤ 4*d+D :=
  VerticalQuintic.full l C Y ny nD ha cs charges sl sc sy

theorem three_entries {I : Type*} [Fintype I] {d y g D k c a : ℤ}
    (l f C Y : I → ℤ) (ny : 0 ≤ y) (ha : 0 < a)
    (cs : c=2*d-4*y-2*a-k) (bound : c ≤ d)
    (charges : ∀ i, 3*(l i+f i) ≤ 3*C i+8*Y i)
    (sl : ∑ i, l i = 2*(3*d-4*y-g-a-k)-D) (sf : ∑ i, f i = g)
    (sc : ∑ i, C i = 3*c) (sy : ∑ i, Y i = y) :
    5*d-4*y-g ≤ 4*d+D :=
  VerticalQuintic.missing l f C Y ny ha cs bound charges sl sf sc sy

end VerticalChecks
