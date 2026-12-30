module
public import CommutingLifts.PlaneGraph
public import CommutingLifts.PencilShift

/-!
# From integral plane interpolation to the universal three-matrix minors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem charmatrix_comm {A Y : Matrix ι ι R} (h : Commute A Y) :
    Y.map C * A.charmatrix = A.charmatrix * Y.map C := by
  rw [charmatrix, RingHom.mapMatrix_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.scalar_apply,
    ← smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
    ← Matrix.map_mul, ← Matrix.map_mul, h.eq]

theorem pencil_dvd {A Y Z : Matrix ι ι R}
    (hY : Commute A Y) (hZ : Commute A Z) (h : Commute Y Z)
    {m : ℕ} (u v : Fin m → ι) {f : Fin m → Exp₂} (hf : Interpolates f) :
    A.charpoly ^ (m - 1) ∣ (columns u v fun j => numerator A (ordered Y Z (f j))).det := by
  have hw := graph_power (P := A.charmatrix) (E := 0) (I := ⊤)
    hf u v A.charpoly_monic.isRegular.left (charmatrix_comm hY) (charmatrix_comm hZ)
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, h.eq, sub_self, Matrix.mul_zero])
    (by simp)
  rw [Fintype.card_fin, Ideal.top_pow, Ideal.mul_top, Ideal.mem_span_singleton] at hw
  have he (e : Exp₂) : (ordered Y Z e).map C = ordered (Y.map C) (Z.map C) e := by
    unfold ordered
    change C.mapMatrix (_ * _) = C.mapMatrix Y ^ _ * C.mapMatrix Z ^ _
    rw [map_mul, map_pow, map_pow]
  simp only [numerator, he]
  exact hw

/-- The three-matrix theorem over rings, conditional here on the universal
integer plane interpolation statement. The hypothesis does not involve
the ring or any of the three matrices. -/
theorem triple_of_interpolation
    (certificate : ∀ (k : ℕ) (g : Fin k → Exp₂), Interpolates g)
    {A Y Z : Matrix ι ι R} (hY : Commute A Y) (hZ : Commute A Z) (h : Commute Y Z)
    {m : ℕ} (hm : Fintype.card ι < m) (u v : Fin m → ι) (a b c : Fin m → ℕ) :
    (columns u v fun j => A ^ a j * (Y ^ b j * Z ^ c j)).det = 0 := by
  apply minor_zero_of_pencil A u v _ (by simpa using hm)
  rw [Fintype.card_fin]
  exact shifted A (ordered Y Z)
    (fun k u v g => pencil_dvd hY hZ h u v (certificate k g)) m u v (fun j => (b j, c j)) a

end Plane

end
end CommutingLifts
