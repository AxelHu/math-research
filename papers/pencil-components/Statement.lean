import PencilComponents

/-! Arithmetic and local-algebra statements, independent of the
geometric identification of components and their transverse rings. -/
namespace PencilComponents.Statement

theorem dimension_bound {v k d s D e : ℕ} (hv : 2 ≤ v) (hD : 2 ≤ D)
    (hd : 1 ≤ d) (h : D = d*s + e) (valid : (d = D ∧ s = 1) ∨ 2 ≤ s) :
    2*(forms v d : ℤ) + forms v e - 5 + (k : ℤ)*(s+1) ≤
      max (2*(forms v D : ℤ) + 2*k - 4) (2*(v : ℤ) + (k : ℤ)*(D+1) - 4) :=
  largest hv hD hd h valid

theorem tangents {v e : ℕ} (hv : 2 ≤ v) (k d s : ℕ) :
    dimFamily v k d s e < dimTangent v k d s e ↔ e > 0 :=
  tangent_gap hv k d s

/-- The normalized coefficient algebra has eight coordinates even over
a commutative ring. It represents square-zero cubics when two is a unit. -/
theorem eight_coordinates (K : Type*) [CommRing K] :
    Nonempty (Cubic.Quot K ≃ₗ[K] (Fin 8 → K)) :=
  ⟨Cubic.normalCoordinates K⟩

theorem square_zero_universal (K R : Type*) [CommRing K] [CommRing R] [Algebra K R]
    (h2 : IsUnit (2 : R)) (z : Fin 4 → R) (hz : Cubic.polynomial z ^ 2 = 0) :
    ∃! f : Cubic.Model K →ₐ[K] R,
      f (Cubic.Model.A K) = z 0 ∧ f (Cubic.Model.B K) = z 1 ∧
      f (Cubic.Model.C K) = z 2 ∧ f (Cubic.Model.D K) = z 3 :=
  ((Cubic.square_zero_iff z h2).mp hz).universal K

theorem length (K : Type*) [Field K] [NeZero (2 : K)] :
    Module.finrank K (MvPolynomial (Fin 4) K ⧸ Cubic.coefficientIdeal K) = 8 :=
  Cubic.square_length K

theorem fibonacci (d e : ℕ) :
    (∑ q ∈ Finset.range ((e*(2*d+e)+2)/2+1),
       (e*(2*d+e)+2-q).choose q) = Nat.fib (e*(2*d+e)+3) :=
  total _

end PencilComponents.Statement
