import ProductFibres.LeafSphereAnchors
import ProductFibres.CoordinateNormalRank
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-! The actual flat-leaf equation produces sphere patches and therefore
paired observations with a nonsingular Jacobian in the original coordinates. -/
noncomputable section
namespace ProductFibres.FlatLeafAnchors
open Set Module Topology LeafSphereAnchors CoordinateNormalRank NormalRank
open scoped Topology
variable {X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [StrictConvexSpace ℝ V]
variable {ι : Type*} {k : ℕ}

abbrev leafDomain (B : Set X) (a : X) (W : Submodule ℝ X) : Set W :=
  (fun w : W=>a+(w:X)) ⁻¹' B

theorem const_on_flat_leaf (F : X→ℝ) (B : Set X) (hB : IsOpen B) (hBc : Convex ℝ B)
    (W : Submodule ℝ X)
    (hF : DifferentiableOn ℝ F B)
    (hFlat : ∀ x∈B,∀ w∈W,fderiv ℝ F x w=0)
    {a : X} {u v : W} (hu : u∈leafDomain B a W) (hv : v∈leafDomain B a W) :
    F (a+(u:X))=F (a+(v:X)) := by
  let L : W→L[ℝ] X := W.subtype.toContinuousLinearMap
  let A (x : W) := a+L x
  let U := leafDomain B a W
  have hO : IsOpen U := hB.preimage (continuous_const.add L.continuous)
  have hC : Convex ℝ U := hBc.affine_preimage (AffineMap.const ℝ W a + L.toLinearMap.toAffineMap)
  have hd {x : W} (hx : x∈U) : HasFDerivAt (F ∘ A) (0 : W→L[ℝ] ℝ) x := by
    have hAt : DifferentiableAt ℝ F (A x) := (hF _ hx).differentiableAt (hB.mem_nhds hx)
    have hD : HasFDerivAt (F ∘ A) ((fderiv ℝ F (A x)).comp L) x :=
      hAt.hasFDerivAt.comp x (L.hasFDerivAt.const_add a)
    have hZ : (fderiv ℝ F (A x)).comp L=0 := by
      ext w
      exact hFlat (A x) hx (L w) w.2
    rwa [hZ] at hD
  exact hC.is_const_of_fderivWithin_eq_zero
    (fun _ hx=>(hd hx).differentiableAt.differentiableWithinAt)
    (fun _ hx=>(hd hx).hasFDerivWithinAt.fderivWithin (hO.uniqueDiffOn _ hx)) hu hv

/-- Starting with the genuine flat-leaf identity on an open convex set and
the actual rank of the restriction, obtain original leaf observations at
which exactly k fixed coordinate directions can be eliminated. -/
theorem flat_leaf_coordinate_anchors
    (G : X→V) (a : X) (c : V) (B : Set X) (hB : IsOpen B) (hBc : Convex ℝ B)
    (ha : a∈B) (hG : ContDiffOn ℝ 1 G B) (hAvoid : ∀ x∈B,G x≠c)
    (hN : ContDiffOn ℝ 2 (fun y : V=>‖y‖) {y | y≠0}) (W : Submodule ℝ X)
    (hFlat : ∀ x∈B,∀ w∈W,fderiv ℝ (fun z=>‖G z-c‖) x w=0)
    (hR : 0<finrank ℝ (fderiv ℝ (fun w : W=>G (a+(w:X))-c) 0).range)
    (hk : k≤finrank ℝ (fderiv ℝ (fun w : W=>G (a+(w:X))-c) 0).range+1)
    (b : Basis ι ℝ V) :
    ∃ (q : X) (y : Fin k→X) (j : Fin k→ι),
      q∈B ∧ (∀ i,y i∈B ∧ y i-q∈W ∧ ‖G (y i)-c‖=‖G q-c‖) ∧
      (normalJacobian (fun x=>fderiv ℝ (fun z : V=>‖z‖) (G x-c))
        (coordinateDirections b j) (y,q)).IsInvertible := by
  let U := leafDomain B a W
  let I : W→L[ℝ] X := W.subtype.toContinuousLinearMap
  let L (w : W) := a+I w
  let f (w : W) := G (L w)-c
  have hL : ContDiff ℝ 1 L := contDiff_const.add I.contDiff
  have hO : IsOpen U := hB.preimage hL.continuous
  have h0 : (0:W)∈U := by
    change a+((0:W):X)∈B
    simpa using ha
  have hF : ContDiffOn ℝ 1 f U := (hG.comp hL.contDiffOn (fun _ hw=>hw)).sub contDiffOn_const
  have hNopen : IsOpen {y : V | y≠0} := isOpen_ne_fun continuous_id continuous_const
  have hGSub : ContDiffOn ℝ 1 (fun x=>G x-c) B := hG.sub contDiffOn_const
  have hMap : MapsTo (fun x=>G x-c) B {y : V | y≠0} :=
    fun x hx=>sub_ne_zero.mpr (hAvoid x hx)
  have hNorm : DifferentiableOn ℝ (fun x=>‖G x-c‖) B :=
    (hN.differentiableOn (by norm_num)).comp (hGSub.differentiableOn (by norm_num)) hMap
  have hSphere (w : W) (hw : w∈U) : ‖f w‖=‖G a-c‖ := by
    have H := const_on_flat_leaf (fun x=>‖G x-c‖) B hB hBc W hNorm hFlat hw h0
    simpa only [Submodule.coe_zero,add_zero] using H
  have hr : 0<‖G a-c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hAvoid a ha))
  obtain ⟨q,z,_,hLI,_⟩ := spherical_leaf_normal_differences f 0 U hO h0 hF hr hSphere hN hR k hk
  let normal (x : X) := fderiv ℝ (fun z : V=>‖z‖) (G x-c)
  let y := fun i=>L (z i)
  let A := ContinuousLinearMap.pi (fun i=>normal (y i)-normal (L q))
  have hA : Function.Surjective A := pi_surjective_of_independent _ hLI
  obtain ⟨j,hj⟩ := some_coordinate_minor_invertible b A hA
  refine ⟨L q,y,j,q.2,fun i=>⟨(z i).2,?_ ,?_⟩,hj⟩
  · change (a+(z i:W))-(a+(q:W))∈W
    rw [add_sub_add_left_eq_sub]
    exact W.sub_mem (z i).1.2 q.1.2
  · exact (hSphere _ (z i).2).trans (hSphere _ q.2).symm

#print axioms const_on_flat_leaf
#print axioms flat_leaf_coordinate_anchors
end ProductFibres.FlatLeafAnchors
