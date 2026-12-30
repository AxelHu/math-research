module
public import CommutingLifts.OrderedPair
public import CommutingLifts.BorderPower

/-!
# Divisibility on the presentation graph from interpolation
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Matrix Polynomial

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

variable {I : Ideal R} {P Y Z Y' Z' E : Matrix ι ι R}

theorem adj_intertwines (hP : IsLeftRegular P.det) (hY : Y * P = P * Y') :
    P.adjugate * Y = Y' * P.adjugate := by
  have h : P.det • (P.adjugate * Y) = P.det • (Y' * P.adjugate) := by
    calc
      _ = P.adjugate * Y * (P * P.adjugate) := by
        rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
      _ = P.adjugate * (Y * P) * P.adjugate := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hY, ← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_mul]
  ext i j
  exact hP (congrArg (fun T : Matrix ι ι R => T i j) h)

theorem divided (P Y Z E : Matrix ι ι R)
    (h : Y * Z - Z * Y = P * E) (he : ∀ i j, E i j ∈ I) :
    Related P.adjugate P.det I (Y * Z) (Z * Y) := by
  refine ⟨E, he, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add, ← Matrix.mul_sub, h, ← Matrix.mul_assoc,
    adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

omit [Fintype κ] [DecidableEq κ] in
private theorem cross_shape (u v : κ → ι) (a b : κ → Exp₂)
    (h : Related P.adjugate P.det I (Y * Z) (Z * Y))
    (hy : P.adjugate * Y = Y' * P.adjugate) (hz : P.adjugate * Z = Z' * P.adjugate) :
    ∃ (A : Matrix κ ι R) (B : Matrix ι κ R) (D : Matrix κ κ R), (∀ i j, D i j ∈ I) ∧
      crossed (fun e => P.adjugate * ordered Y Z e) u v a b =
        A * P.adjugate * B + P.det • D := by
  choose F hF heq using ordered_error h hy hz
  let A := Matrix.of fun i k => ordered Y' Z' (a i) (u i) k
  let B := Matrix.of fun k j => ordered Y Z (b j) k (v j)
  let D := Matrix.of fun i j => F (a i) (b j) (u i) (v j)
  refine ⟨A, B, D, fun i j => hF _ _ _ _, ?_⟩
  ext i j
  rw [crossed, Matrix.of_apply, heq]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, A, B, D, Matrix.of_apply]

/-- Quantitative divisibility on any regular-determinant presentation.
The only input from the combinatorics is the certificate for the exponent list f. -/
theorem graph_power {f : κ → Exp₂} (hf : Interpolates f)
    (u v : κ → ι) (hP : IsLeftRegular P.det) (hY : Y * P = P * Y') (hZ : Z * P = P * Z')
    (h : Y * Z - Z * Y = P * E) (he : ∀ i j, E i j ∈ I) :
    (columns u v (fun j => P.adjugate * ordered Y Z (f j))).det ∈
      Ideal.span {P.det ^ (Fintype.card κ - 1)} * I ^ (Fintype.card κ - Fintype.card ι) := by
  obtain ⟨k, a, b, c, ht⟩ := transfer hf (fun e => P.adjugate * ordered Y Z e) u v
  simp only [Function.comp_def] at ht
  rw [ht]
  apply sum_mem
  intro l _
  obtain ⟨A, B, D, hD, hd⟩ := cross_shape u v (a l) (b l) (divided P Y Z E h he)
    (adj_intertwines hP hY) (adj_intertwines hP hZ)
  rw [hd]
  exact Ideal.mul_mem_left _ _ (border_power P A B D hD hP)

theorem pair_power {f : κ → Exp₂} (hf : Interpolates f)
    (u v : κ → ι) (h : ∀ i j, (Y * Z - Z * Y) i j ∈ I) :
    (columns u v (fun j => ordered Y Z (f j))).det ∈ I ^ (Fintype.card κ - Fintype.card ι) := by
  have hr : IsLeftRegular (1 : Matrix ι ι R).det := by rw [det_one]; exact isRegular_one.left
  have hw := graph_power (P := 1) (Y := Y) (Z := Z) (E := Y * Z - Z * Y) (Y' := Y) (Z' := Z) hf u v hr
    (by rw [Matrix.one_mul, Matrix.mul_one]) (by rw [Matrix.one_mul, Matrix.mul_one])
    (by rw [Matrix.one_mul]) h
  simpa using hw

end Plane

end
end CommutingLifts
