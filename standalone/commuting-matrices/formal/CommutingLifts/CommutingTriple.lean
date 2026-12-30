module
public import CommutingLifts.IntegralAlternant
public import CommutingLifts.PlaneTriple

/-!
# Determinantal bounds and the universal three-matrix theorem
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {I : Ideal R} {P Y Z Y' Z' E : Matrix ι ι R} {m : ℕ}

/-- Quantitative determinantal bound for any regular presentation, over an
arbitrary commutative ring. The excess columns contribute powers of I. -/
theorem presentation (u v : Fin m → ι) (f : Fin m → Exp₂)
    (hP : IsLeftRegular P.det) (hY : Y * P = P * Y') (hZ : Z * P = P * Z')
    (h : Y * Z - Z * Y = P * E) (he : ∀ i j, E i j ∈ I) :
    (columns u v (fun j => P.adjugate * ordered Y Z (f j))).det ∈
      Ideal.span {P.det ^ (m - 1)} * I ^ (m - Fintype.card ι) := by
  simpa only [Fintype.card_fin] using graph_power (integral_interpolation m f) u v hP hY hZ h he

/-- Every extra column contributes one power of any ideal containing
the entries of the commutator. -/
theorem pair (u v : Fin m → ι) (f : Fin m → Exp₂)
    (h : ∀ i j, (Y * Z - Z * Y) i j ∈ I) :
    (columns u v (fun j => ordered Y Z (f j))).det ∈ I ^ (m - Fintype.card ι) := by
  simpa only [Fintype.card_fin] using pair_power (integral_interpolation m f) u v h

theorem resolvent {A : Matrix ι ι R}
    (hY : Commute A Y) (hZ : Commute A Z) (h : Commute Y Z)
    (u v : Fin m → ι) (a b c : Fin m → ℕ) :
    A.charpoly ^ (m - 1) ∣
      (columns u v fun j => numerator A (A ^ a j * (Y ^ b j * Z ^ c j))).det := by
  exact shifted A (ordered Y Z)
    (fun k u v g => pencil_dvd hY hZ h u v (integral_interpolation k g))
    m u v (fun j => (b j, c j)) a

/-- All oversized minors of the three-matrix algebra vanish over every
commutative ring, including rings with nilpotents. -/
theorem triple {A : Matrix ι ι R}
    (hY : Commute A Y) (hZ : Commute A Z) (h : Commute Y Z)
    (hm : Fintype.card ι < m) (u v : Fin m → ι) (a b c : Fin m → ℕ) :
    (columns u v fun j => A ^ a j * (Y ^ b j * Z ^ c j)).det = 0 :=
  triple_of_interpolation integral_interpolation hY hZ h hm u v a b c

end Plane

end
end CommutingLifts
