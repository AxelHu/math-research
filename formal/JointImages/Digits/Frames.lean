import JointImages.Digits.Scalar
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Exact vector coordinates and a bounded left inverse

Select the coordinates among the supplied columns, with no injectivity
or positive rank hypothesis. A continuous extension to the full target lets
us use a ball centred anywhere, not necessarily in the output span.
-/

open Finset Module
noncomputable section
namespace JointImages.Digits

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [NormedSpace ℝ E]

def imageRank (v : I → E) : ℕ := finrank ℝ (Submodule.span ℝ (Set.range v))

/-- The selected columns form a basis of the image. -/
structure Frame (v : I → E) where
  active : Finset I
  size : active.card = imageRank v
  read : E →L[ℝ] (↥active → ℝ)
  dual : ∀ i j : ↥active, read (v i) j = if i = j then 1 else 0
  recover : ∀ i, ∑ j : ↥active, read (v i) j • v j = v i

theorem frame_exists [FiniteDimensional ℝ E] (v : I → E) : Nonempty (Frame v) := by
  classical
  obtain ⟨s, _, _, hspan, hlin⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℝ v)
    (Set.empty_subset (Set.univ : Set I))
  let S := s.toFinset
  have hs : (S : Set I) = s := Set.coe_toFinset s
  let w : ↥S → E := fun j => v j
  have hi : LinearIndependent ℝ w := by
    change LinearIndepOn ℝ v (S : Set I)
    rw [hs]
    exact hlin
  have he : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) := by
    change Submodule.span ℝ (Set.range ((S : Set I).restrict v)) = _
    rw [Set.range_restrict, hs]
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    rw [Set.image_univ] at hspan
    exact Submodule.span_le.mpr hspan
  have hd : S.card = imageRank v := by
    rw [imageRank, ← he, finrank_span_eq_card hi, Fintype.card_coe]
  let U := Submodule.span ℝ (Set.range w)
  let b : Basis (↥S) ℝ U := Basis.span hi
  obtain ⟨L, hL⟩ := b.equivFun.toLinearMap.exists_extend
  let R : E →L[ℝ] (↥S → ℝ) := LinearMap.toContinuousLinearMap L
  have hR (x : U) : R x = b.equivFun x := by
    change (L.comp U.subtype) x = _
    rw [hL]
    rfl
  have hb (i : ↥S) : (b i).val = v i := Basis.coe_span_apply hi i
  refine ⟨⟨S, hd, R, ?_, ?_⟩⟩
  · intro i j
    rw [← hb i, hR, Basis.equivFun_self]
  · intro i
    have hv : v i ∈ U := by
      unfold U
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self i)
    let x : U := ⟨v i, hv⟩
    change ∑ j : ↥S, R x.val j • v j = x.val
    rw [hR]
    have hx := congrArg U.subtype (b.sum_equivFun x)
    rw [map_sum] at hx
    simpa only [map_smul, Submodule.subtype_apply, hb] using hx

def chooseFrame [FiniteDimensional ℝ E] (v : I → E) : Frame v :=
  Classical.choice (frame_exists v)

end JointImages.Digits
