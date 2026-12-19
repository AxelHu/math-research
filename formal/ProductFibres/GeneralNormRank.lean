import ProductFibres.ImmersionFromInjective
import ProductFibres.NormalImmersion
import ProductFibres.NormalRank
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic

/-! Genuine derivatives of a smooth strictly convex norm on a spherical
patch supply strictly more independent normal directions than the patch
dimension. No Euclidean normal formula is used. -/
noncomputable section
namespace ProductFibres.GeneralNormRank
open Set Filter Topology Module
open ImmersionFromInjective NormalImmersion NormalRank
open scoped Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem actual_norm_deriv_supports {x : V} {J : V→L[ℝ] ℝ}
    (hJ : HasFDerivAt (fun z : V=>‖z‖) J x) :
    (∀ y,J y≤‖y‖) ∧ J x=‖x‖ := by
  obtain ⟨φ,hφ,hx⟩ := exists_dual_vector'' ℝ x
  have hBound (y : V) : φ y≤‖y‖ :=
    (le_abs_self _).trans ((φ.le_opNorm y).trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hφ (norm_nonneg y)))
  have he := support_unique hJ hBound hx
  rw [he]
  exact ⟨hBound,hx⟩

variable [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [Nontrivial P]

theorem general_norm_patch_span
    (γ : P→V) (U : Set P) (hU : IsOpen U) (hne : U.Nonempty)
    (hγ : Set.InjOn γ U) {r : ℝ} (hRad : ∀ x∈U,‖γ x‖=r)
    (hDiffer : ∀ x∈U,DifferentiableAt ℝ (fun z : V=>‖z‖) (γ x))
    (hReg : ContDiffOn ℝ 1 (fun x=>fderiv ℝ (fun z : V=>‖z‖) (γ x)) U) :
    ∃ z : U,finrank ℝ P < finrank ℝ (Submodule.span ℝ
      (Set.range (fun y : U=>fderiv ℝ (fun w : V=>‖w‖) (γ y)-
        fderiv ℝ (fun w : V=>‖w‖) (γ z)))) := by
  let normal (x : P) := fderiv ℝ (fun z : V=>‖z‖) (γ x)
  have hNorm (x : P) (hx : x∈U) : (∀ y,normal x y≤‖y‖) ∧ normal x (γ x)=‖γ x‖ :=
    actual_norm_deriv_supports (hDiffer x hx).hasFDerivAt
  have hIn : Set.InjOn normal U := by
    intro x hx y hy he
    have H := hNorm x hx
    have H' := hNorm y hy
    apply hγ hx hy
    exact support_injective H.1 H.2 (he.symm ▸ H'.2) ((hRad x hx).trans (hRad y hy).symm)
  obtain ⟨x,hx,hDx⟩ := injective_fderiv_somewhere_of_injOn normal hU hne hReg hIn
  let z : U := ⟨x,hx⟩
  let S := Submodule.span ℝ (Set.range (fun y : U=>normal y-normal z))
  refine ⟨z,?_ ⟩
  have hNAt : ContDiffAt ℝ 1 normal x := (hReg x hx).contDiffAt (hU.mem_nhds hx)
  have hD := hNAt.hasStrictFDerivAt (by norm_num : (1:WithTop ℕ∞)≠0)
  have hS : ∀ᶠ y in 𝓝 x,normal y-normal x∈S := by
    have hN : ∀ᶠ y in 𝓝 x,y∈U := hU.mem_nhds hx
    exact hN.mono (fun y hy=>Submodule.subset_span ⟨⟨y,hy⟩,rfl⟩)
  have hA : ∀ᶠ y in 𝓝 x,∃ v : V,HasFDerivAt (fun w : V=>‖w‖) (normal y) v ∧
      (∀ w,normal y w≤‖w‖) ∧ normal y v=‖v‖ := by
    have hN : ∀ᶠ y in 𝓝 x,y∈U := hU.mem_nhds hx
    exact hN.mono (fun y hy=>⟨γ y,(hDiffer y hy).hasFDerivAt,hNorm y hy⟩)
  exact immersed_normals_span_strictly_larger normal x (fderiv ℝ normal x) hD hDx S hS hA

theorem general_norm_patch_anchors
    (γ : P→V) (U : Set P) (hU : IsOpen U) (hne : U.Nonempty)
    (hγ : Set.InjOn γ U) {r : ℝ} (hRad : ∀ x∈U,‖γ x‖=r)
    (hDiffer : ∀ x∈U,DifferentiableAt ℝ (fun z : V=>‖z‖) (γ x))
    (hReg : ContDiffOn ℝ 1 (fun x=>fderiv ℝ (fun z : V=>‖z‖) (γ x)) U)
    (k : ℕ) (hk : k≤finrank ℝ P+1) :
    ∃ (z : U) (a : Fin k→U) (J : (Fin k→ℝ)→L[ℝ] V),
      let normal (x : U) := fderiv ℝ (fun w : V=>‖w‖) (γ x)
      LinearIndependent ℝ (fun j=>normal (a j)-normal z) ∧
      (ContinuousLinearMap.pi (fun j=>normal (a j)-normal z)).comp J =
        ContinuousLinearMap.id ℝ (Fin k→ℝ) := by
  obtain ⟨z,hz⟩ := general_norm_patch_span γ U hU hne hγ hRad hDiffer hReg
  let normal (x : U) := fderiv ℝ (fun w : V=>‖w‖) (γ x)
  obtain ⟨a,J,hA,hJ⟩ := select_independent_differences normal z (hk.trans hz)
  exact ⟨z,a,J,hA,hJ⟩


theorem general_norm_dense_anchors
    (γ : P→V) (U A : Set P) (hU : IsOpen U) (hne : U.Nonempty) (hA : Dense A)
    (hγ : Set.InjOn γ U) {r : ℝ} (hRad : ∀ x∈U,‖γ x‖=r)
    (hDiffer : ∀ x∈U,DifferentiableAt ℝ (fun z : V=>‖z‖) (γ x))
    (hReg : ContDiffOn ℝ 1 (fun x=>fderiv ℝ (fun z : V=>‖z‖) (γ x)) U)
    (k : ℕ) (hk : k≤finrank ℝ P+1) :
    ∃ (J : (Fin k→ℝ)→L[ℝ] V) (q : (Fin k→U) × U),
      (∀ i,(q.1 i : P)∈A) ∧ (q.2 : P)∈A ∧
      (normalJacobian (fun x : U=>fderiv ℝ (fun z : V=>‖z‖) (γ x)) J q).IsInvertible := by
  let normal (x : U) := fderiv ℝ (fun z : V=>‖z‖) (γ x)
  have hC : Continuous normal := continuousOn_iff_continuous_restrict.mp hReg.continuousOn
  let D : Set U := Subtype.val ⁻¹' A
  have hDense : Dense D := by
    refine (dense_iff_inter_open.mpr ?_)
    intro S hs hS
    obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hs
    obtain ⟨z,hz⟩ := hS
    obtain ⟨x,hx,hxA⟩ := hA.inter_open_nonempty (T ∩ U) (hT.inter hU) ⟨z,hz,z.2⟩
    exact ⟨⟨x,hx.2⟩,hx.1,hxA⟩
  obtain ⟨z,a,J,_,hJ⟩ := general_norm_patch_anchors γ U hU hne hγ hRad hDiffer hReg k hk
  let given : (Fin k→U) × U := (a,z)
  have hMat := normalMatrix_eq_one normal J given hJ
  obtain ⟨q,hq,hq0,hDet⟩ := dense_anchors_preserve_nonsingular normal hC J univ D
    isOpen_univ hDense given (fun _=>mem_univ _) (mem_univ _) (by rw [hMat,Matrix.det_one]; exact one_ne_zero)
  exact ⟨J,q,(fun i=>(hq i).2),hq0.2,normalJacobian_invertible normal J q hDet⟩

#print axioms general_norm_dense_anchors
#print axioms actual_norm_deriv_supports
#print axioms general_norm_patch_anchors
end ProductFibres.GeneralNormRank
