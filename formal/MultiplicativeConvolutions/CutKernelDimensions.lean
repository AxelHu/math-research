import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! The rank loss on the complement of a finite cut equals the number of independent coordinate constraints after restricting the derivative to its kernel. No general-position assumption on the columns. -/
noncomputable section
namespace MultiplicativeConvolutions.CutKernelDimensions
open Set Module
variable {U V Y : Type*} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
theorem rank_cost (A : U→ₗ[ℝ]V) (R : U→ₗ[ℝ]Y) (S : Submodule ℝ V) (hk : A.ker≤R.ker)
    (hz : S≤(A.domRestrict R.ker).range) :
    finrank ℝ S+finrank ℝ R.range≤finrank ℝ A.range:=by
  let W:=R.ker
  have he : (A.domRestrict W).ker.map W.subtype=A.ker:=by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩;exact hu
    · intro hx;exact ⟨⟨x,hk hx⟩,hx,rfl⟩
  have hd : finrank ℝ (A.domRestrict W).ker=finrank ℝ A.ker:=by
    rw [←he,Submodule.finrank_map_subtype_eq]
  have h₁:=(A.domRestrict W).finrank_range_add_finrank_ker
  have h₂:=A.finrank_range_add_finrank_ker
  have h₃:=R.finrank_range_add_finrank_ker
  have h₄:=Submodule.finrank_mono hz
  change finrank ℝ S≤finrank ℝ (A.domRestrict W).range at h₄
  change finrank ℝ R.range+finrank ℝ W=finrank ℝ U at h₃
  omega
end MultiplicativeConvolutions.CutKernelDimensions
