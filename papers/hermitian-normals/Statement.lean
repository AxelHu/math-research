import HermitianNormals

/-! External checkpoints with the geometric input conditions exposed. -/

namespace NormalTests

theorem simultaneous_correction {R V I J : Type*} [CommRing R]
    [AddCommGroup V] [Module R V]
    (A : V →ₗ[R] (I → R)) (B : I → J → V →ₗ[R] R)
    {p : R} {n : ℕ} (nil : p^n = 0)
    (surj : ∀ y : I → R, ∃ x z, y = A x + p • z)
    (pivot : ∀ i, ∃ v, IsUnit (A v i) ∧
       ∀ j u, A v i * B i j u = A u i * B i j v)
    {x : V} {y : I → R} (init : A x = p • y) :
    ∃ u, ∀ i j, B i j (x + p • u) = 0 :=
  HermitianNormals.interpolate A B nil surj pivot init

theorem final_projection {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (M : ℕ → V →ₗ[K] W) (v : ℕ → V) {ν r : ℕ}
    (νeq : ν = 4*r) (ram : ¬16 ∣ ν)
    (supp : ∀ i, ¬4 ∣ i → M i = 0)
    (lower : ∀ j < r, (∑ p ∈ Finset.antidiagonal j, M p.1 (v p.2)) = 0) :
    ∀ j ≤ r, (∑ p ∈ Finset.antidiagonal j, M p.1 (if 4 ∣ p.2 then v p.2 else 0)) = 0 :=
  HermitianNormals.terminal M v νeq ram supp lower

theorem marked_point {R I : Type*} [CommRing R] [CharP R 2] [Fintype I]
    (u v w : I → R) (ξ : R)
    (fixed : ∀ i, w i ^ 16 = w i)
    (marked : ∀ i, ξ ∣ u i - w i)
    (tangent : (∑ i, u i ^ 4 * v i) = 0) :
    ξ ∣ ∑ i, u i * v i ^ 4 :=
  HermitianNormals.contact u v w ξ fixed marked tangent

theorem compare {H d J E y m s t k : ℕ}
    (deg : 4*d ≤ m)
    (prim : d + 4*J + E = 13*y)
    (height : H + 15*J + 2*E ≤ 46*y)
    (pos : 0 < t) (scale : 0 < k) (marks : J+E = k*s) (curve : y = k*t)
    (count : s ≤ t ∨ ∃ κ, s+4*κ+8 ≤ 5*t ∧ 4*s+2 ≤ 10*t+3*κ) :
    H < m := by
  apply HermitianNormals.final_exclusion deg prim height
  rw [marks, curve]
  exact HermitianNormals.scaled pos scale count

#print axioms simultaneous_correction
#print axioms final_projection
#print axioms marked_point
#print axioms compare

end NormalTests
