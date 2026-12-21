import KleinCorrelations.Minimum
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# From a primitive real kernel line to local angles

The incidence assumption is stated on the actual rows of the table.
The integral content-one assumption is a Bézout identity. No local
factorization assertion is taken as a hypothesis.
-/

noncomputable section

open Real

namespace KleinCorrelations

variable {X J Q : Type*} [Fintype X] [Fintype J] [DecidableEq J] [DecidableEq Q]

/-- Indicator of the player-question slots in one clause. -/
def row (L : J → X → Q) (x : X) : J × Q → ℝ :=
  ∑ j, Pi.single (j, L j x) (1 : ℝ)

/-- A primitive generator over the reals, with integer coordinates. -/
structure KernelLine (L : J → X → Q) (r : X → ℤ) : Prop where
  balanced : ∑ x, (r x : ℝ) • row L x = 0
  line : ∀ c : X → ℝ, ∑ x, c x • row L x = 0 → ∃ t : ℝ, ∀ x, c x = t * (r x : ℝ)
  primitive : ∃ u : X → ℤ, ∑ x, r x * u x = 1

lemma KernelLine.nonzero {L : J → X → Q} {r : X → ℤ} (h : KernelLine L r) :
    ∃ x, 0 < (r x).natAbs := by
  obtain ⟨u, hu⟩ := h.primitive
  by_contra! hz
  have hzero (x : X) : r x = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (hz x))
  simp [hzero] at hu

/-- Solve a system of real linear equations from its compatibility on
the kernel. The extension uses a linear section of the range. -/
private lemma factor {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (A : V →ₗ[ℝ] W) (f : V →ₗ[ℝ] ℝ) (hh : ∀ v, A v = 0 → f v = 0) :
    ∃ g : W →ₗ[ℝ] ℝ, ∀ v, g (A v) = f v := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    A.range_rangeRestrict
  obtain ⟨g, hg⟩ := (f.comp s).exists_extend
  refine ⟨g, fun v => ?_⟩
  have hsec : A (s (A.rangeRestrict v)) = A v :=
    congrArg Subtype.val (LinearMap.congr_fun hs (A.rangeRestrict v))
  have he : f (s (A.rangeRestrict v)) = f v := by
    rw [← sub_eq_zero, ← map_sub]
    exact hh _ (by rw [map_sub, hsec, sub_self])
  exact (LinearMap.congr_fun hg (A.rangeRestrict v)).trans he

theorem KernelLine.localize {L : J → X → Q} {r : X → ℤ} (h : KernelLine L r)
    (a : X → ℝ) (ha : ∑ x, (r x : ℝ) * a x = 0) :
    ∃ θ : J → Q → ℝ, ∀ x, ∑ j, θ j (L j x) = a x := by
  classical
  let A := Fintype.linearCombination ℝ (row L)
  let f := Fintype.linearCombination ℝ a
  have hh (v : X → ℝ) (hv : A v = 0) : f v = 0 := by
    obtain ⟨t, ht⟩ := h.line v hv
    change ∑ x, v x * a x = 0
    simp_rw [ht, mul_assoc, ← Finset.mul_sum, ha, mul_zero]
  obtain ⟨g, hg⟩ := factor A f hh
  refine ⟨fun j q => g (Pi.single (j,q) 1), fun x => ?_⟩
  have hx := hg (Pi.single x 1)
  have hA : A (Pi.single x 1) = row L x := by
    simp [A, Fintype.linearCombination_apply, Pi.single_apply, ite_smul]
  have hf : f (Pi.single x 1) = a x := by
    simp [f, Fintype.linearCombination_apply, Pi.single_apply]
  rwa [hA, hf, row, map_sum] at hx

end KleinCorrelations
