import VerticalQuintic.Lanes

/-! Cancellation in the nilpotent third lane. The kernel hypothesis
is exactly the special property used at precision 3 w. -/
namespace VerticalQuintic
variable {R k : Type*} [CommRing R] [CharP R 2] [CommRing k]

omit [CharP R 2] in
theorem cancel_lane (π : R →+* k) (η j c d A B r₀ r₂ p : R)
    (thick : ∀ z, η^3*z = 0 ↔ π z = 0)
    (small : π c = 0) (hj : IsUnit j) (ha : IsUnit A)
    (one : η*j^2*(A*r₂+η^2*c*j^2*r₀) = 0)
    (two : η*j^2*(B*r₂+η^2*d*j^2*r₀) = η^3*p^4) :
    η*r₂ = 0 ∧ (π p)^4 = (π j)^4*π d*π r₀ := by
  have nil := (thick c).mpr small
  have first : j^2*A*(η*r₂)=0 := by
    calc
      _ = η*j^2*(A*r₂+η^2*c*j^2*r₀)-η^3*c*(j^4*r₀) := by ring
      _ = _ := by rw [one, nil, zero_mul, sub_zero]
  have kill : η*r₂=0 := ((hj.pow 2).mul ha).mul_right_inj.mp (by rw [first,mul_zero])
  have last : η^3*(p^4-j^4*d*r₀)=0 := by
    calc
      _ = η^3*p^4-η*j^2*(B*r₂+η^2*d*j^2*r₀)+(η*r₂)*(j^2*B) := by ring
      _ = 0 := by rw [two, kill, zero_mul, sub_self, add_zero]
  refine ⟨kill, ?_⟩
  simpa only [map_sub, map_mul, map_pow, sub_eq_zero] using (thick _).mp last

theorem Lane.extract {t : R} (L : Lane R t) (π : R →+* k)
    (x j r₀ r₂ η c d f g p : R)
    (hx : x ∈ L.E) (hj : j ∈ L.E) (hr : r₀ ∈ L.D) (hs : r₂ ∈ L.D)
    (he : η ∈ L.D) (hc : c ∈ L.D) (hd : d ∈ L.D) (hf : f ∈ L.D) (hg : g ∈ L.D)
    (thick : ∀ z, η^3*z = 0 ↔ π z = 0)
    (small : π c = 0) (uj : IsUnit j) (uf : IsUnit (c*x^2+f))
    (one : L.take (j*H c d f g (x+η*t*j)*(r₀+t^2*r₂)) = 0)
    (two : L.take ((x+η*t*j)*(j*H c d f g (x+η*t*j)*(r₀+t^2*r₂))) = η^3*p^4) :
    η*r₂ = 0 ∧ (π p)^4 = (π j)^4*π d*π r₀ := by
  obtain ⟨a,b⟩ := L.cubic hx hj hr hs he hc hd hf hg
  exact cancel_lane π η j c d _ (d*x^2+g) r₀ r₂ p thick small uj uf
    (a.symm.trans one) (b.symm.trans two)

theorem projected_ratio (c₁ c₂ p q j d r₁ r₂ f : k)
    (ep : p^4=j^4*d*r₁) (eq : q^4=j^4*d*r₂)
    (one : c₁=f*r₁) (two : c₂=f*r₂) :
    c₁*q^4=c₂*p^4 := by
  rw [one,two,ep,eq]; ring

end VerticalQuintic
