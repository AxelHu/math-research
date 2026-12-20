import TwoLines.Geometry
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Finite vertical projections and arithmetic sums

All dimensions below are Hausdorff dimensions in the extended nonnegative
reals. Each horizontal fiber is the range of an isometry of the real line.
-/

namespace TwoLines

noncomputable section

open Set
open scoped Pointwise ENNReal

variable {K L : Set ℂ}

theorem dimH_le_one_of_finite_im (hK : (Complex.im '' K).Finite) : dimH K ≤ 1 := by
  let line (t : ℝ) := (fun r : ℝ => (r : ℂ) + (t : ℂ) * Complex.I) '' univ
  have hs : K ⊆ ⋃ t : (Complex.im '' K), line t := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z.im, mem_image_of_mem Complex.im hz⟩, z.re, mem_univ _,
      Complex.re_add_im z⟩
  letI := hK.fintype
  apply (dimH_mono hs).trans
  rw [dimH_iUnion]
  refine iSup_le fun t => ?_
  have hiso : Isometry (fun r : ℝ => (r : ℂ) + (t.val : ℂ) * Complex.I) :=
    (isometry_add_right _).comp Complex.isometry_ofReal
  exact ((hiso.dimH_image univ).trans Real.dimH_univ).le

theorem empty_interior_of_finite_im (hK : (Complex.im '' K).Finite) :
    interior K = ∅ := by
  by_contra h
  have hd := Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr h)
  have hu := dimH_le_one_of_finite_im hK
  rw [hd, Complex.finrank_real_complex] at hu
  norm_num at hu

theorem im_add (K L : Set ℂ) :
    Complex.im '' (K + L) = Complex.im '' K + Complex.im '' L := by
  ext t
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ hy, rfl⟩
  · intro ht
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩ := mem_add.mp ht
    exact ⟨x + y, mem_add.mpr ⟨x, hx, y, hy, rfl⟩, rfl⟩

theorem finite_im_sum (hK : (Complex.im '' K).Finite)
    (hL : (Complex.im '' L).Finite) : (Complex.im '' (K + L)).Finite := by
  rw [im_add]
  exact hK.add hL

theorem finite_im_nsmul (hK : (Complex.im '' K).Finite) (m : ℕ) :
    (Complex.im '' (m • K)).Finite := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact finite_im_sum ih hK

theorem horizontal_segment_sum (hK : (Complex.im '' K).Finite) (hne : K.Nonempty)
    {x y : ℂ} (hxy : x ≠ y) (him : x.im = y.im) :
    dimH (K + segment ℝ x y) = 1 := by
  apply le_antisymm
  · apply dimH_le_one_of_finite_im
    apply finite_im_sum hK
    apply (Set.finite_singleton x.im).subset
    rintro _ ⟨_, ⟨a, b, _, _, hab, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff, Complex.add_im, Complex.smul_im, Complex.smul_im,
        ← him, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]
  · obtain ⟨z, hz⟩ := hne
    have hs : (fun w => z + w) '' segment ℝ x y ⊆ K + segment ℝ x y := by
      rintro _ ⟨w, hw, rfl⟩
      exact mem_add.mpr ⟨z, hz, w, hw, rfl⟩
    have hd := dimH_mono hs
    rw [(isometry_add_left z).dimH_image] at hd
    exact (Real.dimH_segment hxy).symm.le.trans hd

variable {N : ℕ} [NeZero N]

theorem full_affine_span (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) :
    affineSpan ℝ K = ⊤ := by
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ ℂ ℂ hne]
  by_contra h
  obtain ⟨A, ha, hk⟩ := (vectorSpan ℝ K).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr h)
  obtain ⟨x, hx⟩ := hne
  apply ha
  apply affine_functional_constant hK hi ⟨x, hx⟩ A (c := A x)
  intro y hy
  have hf := LinearMap.mem_ker.mp (hk (vsub_mem_vectorSpan ℝ hy hx))
  rw [vsub_eq_sub, map_sub, sub_eq_zero] at hf
  exact hf

theorem finite_projection (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) :
    (Complex.im '' K).Finite := by
  rw [two_levels hK hi hne]
  exact (Set.finite_singleton _).insert _

theorem vertical_dimension (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) :
    dimH (Complex.im '' K) = 0 :=
  dimH_finite (finite_projection hK hi hne)

theorem sum_dimension (hK : K ⊆ box) (hi : invEq N K) (hne : K.Nonempty) (m : ℕ) :
    dimH (m • K) ≤ 1 ∧ interior (m • K) = ∅ := by
  have ht := finite_im_nsmul (finite_projection hK hi hne) m
  exact ⟨dimH_le_one_of_finite_im ht, empty_interior_of_finite_im ht⟩

end
end TwoLines
