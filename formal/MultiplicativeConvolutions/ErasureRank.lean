import MultiplicativeConvolutions.ErasedLineDecode
import MultiplicativeConvolutions.OriginalRateKernelInvariant
import MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit

/-! A transverse erasure removes at most one rank and enlarges the
kernel. If the kernel changes, it removes exactly one rank. -/
noncomputable section
namespace MultiplicativeConvolutions.ErasureRank
open Module
open MultiplicativeConvolutions.ClockMatrixObservations
open MultiplicativeConvolutions.TransverseProjectionFamily
open MultiplicativeConvolutions.ErasedLineDecode
open MultiplicativeConvolutions.ProjectionGridAmbiguity
open MultiplicativeConvolutions.OriginalRateKernelInvariant
open MultiplicativeConvolutions.OriginalPointwiseDisplacementDeficit
open scoped Classical BigOperators
variable {I J : Type*} [Fintype I] [Fintype J]

def erase (P : J→I→ℝ) (z : J→ℝ) := projectedObservation P (transverse z)

theorem erase_linear (P : J→I→ℝ) (z : J→ℝ) :
    matrixLinear (erase P z)=(matrixLinear (transverse z)).comp (matrixLinear P) := by
  apply LinearMap.ext
  intro x
  exact (matrixRead_composition (transverse z) P x).symm

theorem kernel_transverse (z : J→ℝ) (hz : ∃ j,0 < |z j|) :
    LinearMap.ker (matrixLinear (transverse z))=Submodule.span ℝ {z} := by
  obtain ⟨j,hj⟩ := hz
  apply le_antisymm
  · intro x hx
    change matrixRead (transverse z) x=0 at hx
    apply Submodule.mem_span_singleton.mpr
    refine ⟨(∑ i,z i*x i)/squareMass z,?_⟩
    funext l
    have h := congrFun hx l
    rw [transverse_read] at h
    change _ * z l=x l
    change x l-z l*((∑ i,z i*x i)/squareMass z)=0 at h
    linarith only [h]
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟩
    exact transverse_annihilates z (squareMass_pos z j hj)

theorem kernel_le_erase (P : J→I→ℝ) (z : J→ℝ) :
    LinearMap.ker (matrixLinear P) ≤ LinearMap.ker (matrixLinear (erase P z)) := by
  rw [erase_linear]
  exact LinearMap.ker_le_ker_comp _ _

theorem erase_rank_exact (P : J→I→ℝ) (z : J→ℝ) (hz : ∃ j,0 < |z j|)
    (hk : LinearMap.ker (matrixLinear P)≠LinearMap.ker (matrixLinear (erase P z))) :
    finrank ℝ (LinearMap.range (matrixLinear (erase P z)))+1=finrank ℝ (LinearMap.range (matrixLinear P)) := by
  let A := matrixLinear P
  let B := matrixLinear (transverse z)
  let R := B.domRestrict (LinearMap.range A)
  have hEq : LinearMap.range R=LinearMap.range (matrixLinear (erase P z)) := by
    rw [erase_linear,LinearMap.range_comp,LinearMap.range_domRestrict]
  have hK : finrank ℝ (LinearMap.ker B)=1 := by
    obtain ⟨i,hi⟩ := hz
    have hn : z≠0 := by intro h;simp [h] at hi
    rw [show LinearMap.ker B=Submodule.span ℝ {z} from kernel_transverse z ⟨i,hi⟩]
    exact finrank_span_singleton hn
  let inj : LinearMap.ker R→ₗ[ℝ]LinearMap.ker B :=
    ((LinearMap.range A).subtype.comp (LinearMap.ker R).subtype).codRestrict _ (fun x=>x.property)
  have hinj : Function.Injective inj := fun x y h=>Subtype.ext (Subtype.ext (congrArg (fun t : LinearMap.ker B=>(t.val : J→ℝ)) h))
  have hU : finrank ℝ (LinearMap.ker R)≤1 := (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq hK
  have ht := R.finrank_range_add_finrank_ker
  rw [hEq] at ht
  have hn := A.finrank_range_add_finrank_ker
  have he := (matrixLinear (erase P z)).finrank_range_add_finrank_ker
  have hs : finrank ℝ (LinearMap.ker A)<finrank ℝ (LinearMap.ker (matrixLinear (erase P z))) := by
    by_contra! h
    exact hk (Submodule.eq_of_le_of_finrank_le (kernel_le_erase P z) h)
  change finrank ℝ (LinearMap.range (matrixLinear (erase P z)))+1=finrank ℝ (LinearMap.range A)
  omega

end MultiplicativeConvolutions.ErasureRank
