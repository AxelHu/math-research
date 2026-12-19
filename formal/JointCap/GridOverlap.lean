import JointCap.GridGeometry

/-! A uniform finite neighborhood on the labels of the stopped centers
and the labels of their affine continuations. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {ι V Y : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {c D n R M : ℝ} {φ : Y → EuclideanSpace ℝ ι} {Q : V →L[ℝ] Y}
  {x y : EuclideanSpace ℝ ι} {a : Family V}

/-- Possible labels within a displacement D exp(-n). The bound has no n
or translation parameter. -/
def cubeNeighbors (c D : ℝ) (z : ι → ℤ) : Set (ι → ℤ) :=
  {w | ∀ i, |w i - z i| ≤ (⌈D / c⌉₊ : ℤ)}

def cubeNeighborCount (d : ℕ) (c D : ℝ) : ℕ := (2 * ⌈D / c⌉₊ + 1) ^ d

omit [Fintype ι] in
theorem cubeNeighbors_symm {z w : ι → ℤ} (h : w ∈ cubeNeighbors c D z) :
    z ∈ cubeNeighbors c D w := by
  intro i
  rw [abs_sub_comm]
  exact h i

theorem cubeNeighbors_card (c D : ℝ) (z : ι → ℤ) :
    (cubeNeighbors c D z).Finite ∧
      (cubeNeighbors c D z).ncard ≤ cubeNeighborCount (Fintype.card ι) c D := by
  let N := 2 * ⌈D / c⌉₊
  have hinj : Set.InjOn (cubeResidue N) (cubeNeighbors c D z) := by
    apply cubeResidue_injective
    intro v hv w hw i
    have hv' := (abs_le.mp (hv i)).2
    have hw' := (abs_le.mp (hw i)).1
    dsimp [N]
    omega
  have hmap : Set.MapsTo (cubeResidue N) (cubeNeighbors c D z) Set.univ :=
    fun _ _ => Set.mem_univ _
  refine ⟨Set.Finite.of_injOn hmap hinj Set.finite_univ, ?_⟩
  have hcard := Set.ncard_le_ncard_of_injOn (cubeResidue N) (fun _ hx => hmap hx) hinj
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard

theorem cubeNeighbors_mem (hc : 0 < c) (o : ι → ℝ) (h : dist x y ≤ D * exp (-n)) :
    cubeLabel c n o x ∈ cubeNeighbors c D (cubeLabel c n o y) := by
  intro i
  have h₁ := cubeLabel_span hc o h i
  have h₂ := cubeLabel_span hc o (show dist y x ≤ D * exp (-n) by rwa [dist_comm]) i
  rw [abs_le]
  exact ⟨by omega, h₁⟩

theorem centerCube_neighbor (hφ : Isometry φ) (hc : 0 < c) (hM : ‖Q‖ ≤ M)
    (o : ι → ℝ) {i : a.I} (hU : ‖a.U i‖ ≤ 1) (ht : n ≤ a.duration i)
    {u : V} (hu : ‖u‖ ≤ R) :
    cubeLabel c n o (φ (Q (a.atPoint i u))) ∈
      cubeNeighbors c (M * R) (centerCube a Q φ c n o i) := by
  apply cubeNeighbors_mem hc o
  rw [hφ.dist_eq]
  apply (center_dist (a := a) Q hU ht hu).trans
  rw [mul_assoc M, mul_comm R]
  have hR := (norm_nonneg u).trans hu
  exact mul_le_mul_of_nonneg_right hM (mul_nonneg (exp_pos _).le hR)

/-- A single finite relation covers all the coupled pairs, in both directions. -/
theorem centerCube_overlap (hφ : Isometry φ) (hc : 0 < c) (hM : ‖Q‖ ≤ M)
    (o : ι → ℝ) (hU : ∀ i, ‖a.U i‖ ≤ 1) (ht : ∀ i, n ≤ a.duration i) (R : ℝ) :
    ∃ N : (ι → ℤ) → Set (ι → ℤ),
      (∀ z, (N z).Finite ∧ (N z).ncard ≤ cubeNeighborCount (Fintype.card ι) c (M * R)) ∧
      ∀ i u, ‖u‖ ≤ R →
        let z := centerCube a Q φ c n o i
        let w := cubeLabel c n o (φ (Q (a.atPoint i u)))
        w ∈ N z ∧ z ∈ N w := by
  refine ⟨cubeNeighbors c (M * R), cubeNeighbors_card _ _, fun i u hu => ?_⟩
  have h := centerCube_neighbor (a := a) (i := i) hφ hc hM o (hU i) (ht i) hu
  exact ⟨h, cubeNeighbors_symm h⟩

end JointCap
