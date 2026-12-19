import JointCap.GridBoxes
import JointCap.GridReverse

/-! The grid comparison on a finite set of stopped centers.
The same constants work at every time and every translation. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {V Y ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {c n R M : ℝ}

/-- Largest side coefficient for positive dimension, and 1 in dimension zero. -/
def cubeSide (d : ℕ) : ℝ := 1 / sqrt (max (d : ℝ) 1)

theorem cubeSide_pos (d : ℕ) : 0 < cubeSide d :=
  div_pos zero_lt_one (sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))

theorem cubeSide_sq (d : ℕ) : (d : ℝ) * cubeSide d ^ 2 ≤ 1 := by
  have hpos : 0 < max (d : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [cubeSide, div_pow, sq_sqrt hpos.le, one_pow, ← mul_div_assoc, mul_one, div_le_one hpos]
  exact le_max_left _ _

/-- Projections of the stopped centers, expressed in isometric coordinates. -/
def centerCube (a : Family V) (Q : V →L[ℝ] Y) (φ : Y → EuclideanSpace ℝ ι)
    (c n : ℝ) (o : ι → ℝ) (i : a.I) : ι → ℤ :=
  cubeLabel c n o (φ (Q (a.b i)))

def cubeBudget (d : ℕ) (c R M : ℝ) : ℝ :=
  cubeCount d c (2 + 2 * R + 2 * R * M)

theorem cubeBudget_pos (d : ℕ) (c R M : ℝ) : 0 < cubeBudget d c R M :=
  Nat.cast_pos.mpr (cubeCount_pos _ _ _)

theorem gridCells_coe {B : Type*} (a : Family V) (k : a.I → B) (s : Finset a.I) :
    (gridCells a k s : Set B) = k '' (s : Set a.I) := by
  rw [gridCells, Finset.coe_image]

variable [Fintype ι] {φ : Y → EuclideanSpace ℝ ι} {Q : V →L[ℝ] Y}

theorem centerCube_bound (a : Family V) (hφ : Isometry φ) (hc : 0 < c)
    (hR : 0 ≤ R) (hM : ‖Q‖ ≤ M) (n : ℝ) (o : ι → ℝ) :
    GridBound a Q R n (centerCube a Q φ c n o) (cubeBudget (Fintype.card ι) c R M) := by
  intro s hs
  let g := fun i => φ (Q (a.b i))
  let D := 2 + 2 * R + 2 * R * M
  have hd : ∀ x ∈ g '' (s : Set a.I), ∀ y ∈ g '' (s : Set a.I), dist x y ≤ D * exp (-n) := by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    rw [show dist (g i) (g j) = _ from hφ.dist_eq (Q (a.b i)) (Q (a.b j))]
    apply (hs i hi j hj).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    exact add_le_add_right (mul_le_mul_of_nonneg_left hM (mul_nonneg (by norm_num) hR)) _
  have h := (cubeLabel_count hc o hd).2
  rw [Set.image_image] at h
  apply Nat.cast_le.mpr
  rw [← Set.ncard_coe_finset, gridCells_coe]
  exact h

theorem centerCube_clique (a : Family V) (Q : V →L[ℝ] Y) (hφ : Isometry φ)
    (hc : 0 < c) (hd : (Fintype.card ι : ℝ) * c^2 ≤ 1) (hR : 0 ≤ R)
    (n : ℝ) (o : ι → ℝ) :
    GridClique a Q R n (centerCube a Q φ c n o) := by
  intro i j hij
  have ht := cubeLabel_diameter hc hd hij
  rw [hφ.dist_eq] at ht
  apply ht.trans
  apply le_mul_of_one_le_left (exp_pos _).le
  have hnonneg := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hR) (norm_nonneg Q)
  linarith only [hnonneg, hR]

theorem centerCube_geometry (a : Family V) (hφ : Isometry φ)
    (hc : 0 < c) (hd : (Fintype.card ι : ℝ) * c^2 ≤ 1)
    (hR : 0 ≤ R) (hM : ‖Q‖ ≤ M) (n : ℝ) (o : ι → ℝ) :
    0 < cubeBudget (Fintype.card ι) c R M ∧
    GridBound a Q R n (centerCube a Q φ c n o) (cubeBudget (Fintype.card ι) c R M) ∧
    GridClique a Q R n (centerCube a Q φ c n o) :=
  ⟨cubeBudget_pos _ _ _ _, centerCube_bound a hφ hc hR hM n o,
    centerCube_clique a Q hφ hc hd hR n o⟩

section Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def orthoCube (a : Family V) (P : V →L[ℝ] E) (n : ℝ) (o : Fin (Module.finrank ℝ E) → ℝ) :=
  centerCube a P (stdOrthonormalBasis ℝ E).repr (cubeSide (Module.finrank ℝ E)) n o

theorem orthoCube_geometry (a : Family V) {P : V →L[ℝ] E} (hR : 0 ≤ R) (hM : ‖P‖ ≤ M)
    (n : ℝ) (o : Fin (Module.finrank ℝ E) → ℝ) :
    let d := Module.finrank ℝ E
    0 < cubeBudget d (cubeSide d) R M ∧
    GridBound a P R n (orthoCube a P n o) (cubeBudget d (cubeSide d) R M) ∧
    GridClique a P R n (orthoCube a P n o) := by
  have h := centerCube_geometry a (stdOrthonormalBasis ℝ E).repr.isometry
    (cubeSide_pos (Module.finrank ℝ E)) (by rw [Fintype.card_fin]; exact cubeSide_sq _)
    hR hM n o
  rw [Fintype.card_fin] at h
  exact h

end Orthogonal

end JointCap
