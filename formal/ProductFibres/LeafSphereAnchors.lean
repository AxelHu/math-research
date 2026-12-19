import ProductFibres.GeneralNormRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-! A genuine sphere patch of the required dimension can be taken by
restricting to a complement of the leaf derivative's kernel. Smoothness
of the normal field is obtained from the smooth norm itself. -/
noncomputable section
namespace ProductFibres.LeafSphereAnchors
open Set Filter Topology Module GeneralNormRank NormalRank
open scoped Topology

variable {X V : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem locally_injOn_of_injective_fderiv (f : X→V) (z : X) (hf : ContDiffAt ℝ 1 f z)
    {D : X→L[ℝ] V} (hD : HasFDerivAt f D z) (hIn : Function.Injective D) :
    ∃ U : Set X, IsOpen U ∧ z∈U ∧ Set.InjOn f U := by
  letI : CompleteSpace X := FiniteDimensional.complete ℝ X
  obtain ⟨l,hl⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hIn)
  let L := l.toContinuousLinearMap
  let g : X→X := L ∘ f
  have hg : ContDiffAt ℝ 1 g z := L.contDiff.contDiffAt.comp z hf
  have hInv : L.comp D=ContinuousLinearMap.id ℝ X := ContinuousLinearMap.ext fun x=>congrArg (fun D : X→ₗ[ℝ] X=>D x) hl
  have hID : HasFDerivAt g (ContinuousLinearEquiv.refl ℝ X : X→L[ℝ] X) z := by
    change HasFDerivAt g (ContinuousLinearMap.id ℝ X) z
    rw [←hInv]
    exact L.hasFDerivAt.comp z hD
  have hLeft := (hg.hasStrictFDerivAt' hID (by norm_num)).eventually_left_inverse
  obtain ⟨U,hUL,hU,hz⟩ := _root_.mem_nhds_iff.mp hLeft
  refine ⟨U,hU,hz,?_⟩
  intro x hx y hy he
  exact (hUL hx).symm.trans ((congrArg _ (congrArg L he)).trans (hUL hy))

/-- Every positive-rank sphere-valued map contains a sphere chart of dimension
exactly the rank at any prescribed point. This needs no global constant-rank
assumption. -/
theorem rank_sphere_patch (f : X→V) (z : X) (B : Set X) (hB : IsOpen B) (hz : z∈B)
    (hf : ContDiffOn ℝ 1 f B) {r : ℝ} (hS : ∀ x∈B,‖f x‖=r) :
    ∃ (E : Submodule ℝ X) (U : Set E), IsOpen U ∧ (0:E)∈U ∧
      finrank ℝ E=finrank ℝ (fderiv ℝ f z).range ∧
      (∀ x∈U,z+(x:X)∈B) ∧
      Set.InjOn (fun x : E=>f (z+(x:X))) U ∧
      ContDiffOn ℝ 1 (fun x : E=>f (z+(x:X))) U ∧
      (∀ x∈U,‖f (z+(x:X))‖=r) := by
  let D := fderiv ℝ f z
  obtain ⟨E,hE⟩ := Submodule.exists_isCompl D.ker
  have hR := LinearMap.finrank_range_add_finrank_ker D.toLinearMap
  have hC := Submodule.finrank_add_eq_of_isCompl hE
  have hDim : finrank ℝ E=finrank ℝ D.range := by omega
  let I : E→L[ℝ] X := E.subtype.toContinuousLinearMap
  let L (x : E) := z+I x
  have hL : ContDiff ℝ 1 L := contDiff_const.add I.contDiff
  have hL0 : L 0=z := by simp [L]
  have hD₀ := ((hf _ hz).contDiffAt (hB.mem_nhds hz)).differentiableAt (by norm_num)
  have hAt : ContDiffAt ℝ 1 f (L 0) := hL0 ▸ ((hf _ hz).contDiffAt (hB.mem_nhds hz))
  have hD : HasFDerivAt (f ∘ L) (D.comp I) 0 := by
    have ha : HasFDerivAt f D (L 0) := hL0 ▸ hD₀.hasFDerivAt
    exact ha.comp 0 (I.hasFDerivAt.const_add z)
  have hDinj : Function.Injective (D.comp I) := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    have hDx : D (x:X)=0 := hx
    have hx0 : (x:X)=0 := (Submodule.disjoint_def.mp hE.disjoint) (x:X) hDx x.2
    exact (Submodule.mem_bot ℝ).mpr (Subtype.ext hx0)
  obtain ⟨U,hU,hUz,hIn⟩ :=
    locally_injOn_of_injective_fderiv (f ∘ L) 0 (hAt.comp 0 hL.contDiffAt) hD hDinj
  let W := U ∩ L ⁻¹' B
  have hW : IsOpen W := hU.inter (hB.preimage hL.continuous)
  have hW0 : (0:E)∈W := by
    refine ⟨hUz,?_⟩
    change L 0∈B
    simpa only [hL0] using hz
  have hWB : MapsTo L W B := fun _ hx=>hx.2
  exact ⟨E,W,hW,hW0,hDim,hWB,hIn.mono inter_subset_left,
    hf.comp hL.contDiffOn hWB,fun x hx=>hS (L x) (hWB hx)⟩


variable [StrictConvexSpace ℝ V]

/-- For a full-rank local leaf patch on a positive radius sphere, the true
norm derivative furnishes independent differences in the ambient codomain.
The points in this statement lie in the original leaf domain, not in a
hypothetical auxiliary chart. -/
theorem spherical_leaf_normal_differences
    (f : X→V) (z : X) (B : Set X) (hB : IsOpen B) (hz : z∈B)
    (hf : ContDiffOn ℝ 1 f B) {r : ℝ} (hr : 0<r)
    (hS : ∀ x∈B,‖f x‖=r)
    (hN : ContDiffOn ℝ 2 (fun y : V=>‖y‖) {y | y≠0})
    (hR : 0<finrank ℝ (fderiv ℝ f z).range) (k : ℕ)
    (hk : k≤finrank ℝ (fderiv ℝ f z).range+1) :
    ∃ (q : B) (a : Fin k→B) (J : (Fin k→ℝ)→L[ℝ] V),
      let normal (x : B) := fderiv ℝ (fun y : V=>‖y‖) (f x)
      LinearIndependent ℝ (fun j=>normal (a j)-normal q) ∧
      (ContinuousLinearMap.pi (fun j=>normal (a j)-normal q)).comp J =
        ContinuousLinearMap.id ℝ (Fin k→ℝ) := by
  obtain ⟨E,U,hU,hU0,hDim,hSub,hIn,hDiff,hSphere⟩ := rank_sphere_patch f z B hB hz hf hS
  let γ (x : E) := f (z+(x:X))
  haveI : Nontrivial E := Module.finrank_pos_iff.mp (hDim.symm ▸ hR)
  have hNopen : IsOpen {y : V | y≠0} := isOpen_ne_fun continuous_id continuous_const
  have hMap : MapsTo γ U {y | y≠0} := by
    intro x hx e
    have he : γ x=0 := e
    have h := hSphere x hx
    change ‖γ x‖=r at h
    simp [he] at h
    exact hr.ne' h.symm
  have hDiffer (x : E) (hx : x∈U) : DifferentiableAt ℝ (fun y : V=>‖y‖) (γ x) :=
    ((hN _ (hMap hx)).contDiffAt (hNopen.mem_nhds (hMap hx))).differentiableAt (by norm_num)
  have hReg : ContDiffOn ℝ 1 (fun x=>fderiv ℝ (fun y : V=>‖y‖) (γ x)) U :=
    (hN.fderiv_of_isOpen hNopen (by norm_num : (1:WithTop ℕ∞)+1≤2)).comp hDiff hMap
  have hk' : k≤finrank ℝ E+1 := by simpa only [hDim] using hk
  obtain ⟨q,a,J,hLI,hID⟩ :=
    general_norm_patch_anchors γ U hU ⟨0,hU0⟩ hIn hSphere hDiffer hReg k hk'
  let L (x : U) : B := ⟨z+(x:E),hSub x x.2⟩
  exact ⟨L q,fun j=>L (a j),J,hLI,hID⟩

#print axioms spherical_leaf_normal_differences

#print axioms locally_injOn_of_injective_fderiv
#print axioms rank_sphere_patch
end ProductFibres.LeafSphereAnchors
