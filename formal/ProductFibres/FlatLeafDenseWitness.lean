import ProductFibres.DenseProjectedPairs
import Mathlib.Tactic

/-! A flat local leaf of the claimed rank really has a witness indexed by
a prescribed countable dense base and directions, with one coordinate minor. -/
noncomputable section
namespace ProductFibres.FlatLeafDenseWitness
open Set Module Topology NormalRank CoordinateNormalRank
  FlatLeafAnchors DenseProjectedPairs
variable {X V : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [StrictConvexSpace ℝ V]
variable {ι : Type*} {k : ℕ}

theorem flat_leaf_dense_witness
    (G : X→V) (a : X) (c : V) (B A : Set X) (hA : Dense A)
    (hB : IsOpen B) (hBc : Convex ℝ B)
    (ha : a∈B) (hG : ContDiffOn ℝ 1 G B) (hAvoid : ∀ x∈B,G x≠c)
    (hN : ContDiffOn ℝ 2 (fun y : V=>‖y‖) {y | y≠0}) (W : Submodule ℝ X)
    (P : X→L[ℝ] X) (hP : ∀ w∈W,P w=w) (hIm : ∀ x,P x∈W)
    (hFlat : ∀ x∈B,∀ w∈W,fderiv ℝ (fun z=>‖G z-c‖) x w=0)
    (hR : 0<finrank ℝ (fderiv ℝ (fun w : W=>G (a+(w:X))-c) 0).range)
    (hk : k≤finrank ℝ (fderiv ℝ (fun w : W=>G (a+(w:X))-c) 0).range+1)
    (b : Basis ι ℝ V) :
    ∃ (q : A) (v : Fin k→A) (j : Fin k→ι),
      (q:X)∈B ∧ (∀ i,(q:X)+P (v i)∈B ∧ ‖G ((q:X)+P (v i))-c‖=‖G q-c‖) ∧
      (normalJacobian (fun x=>fderiv ℝ (fun y : V=>‖y‖) (G x-c))
        (coordinateDirections b j) (projectedTuple P (fun i=>v i,q))).IsInvertible := by
  obtain ⟨u,y,j,hu,hy,hRank⟩ := flat_leaf_coordinate_anchors G a c B hB hBc ha hG hAvoid hN W
    hFlat hR hk b
  have hNopen : IsOpen {y : V | y≠0} := isOpen_ne_fun continuous_id continuous_const
  have hMap : MapsTo (fun x=>G x-c) B {y : V | y≠0} :=
    fun x hx=>sub_ne_zero.mpr (hAvoid x hx)
  have hCont : ContDiffOn ℝ 1 (fun x=>G x-c) B := hG.sub contDiffOn_const
  have hSmooth := hN.fderiv_of_isOpen hNopen (by norm_num : (1:WithTop ℕ∞)+1≤2)
  have hNC : ContinuousOn (fun x=>fderiv ℝ (fun y : V=>‖y‖) (G x-c)) B :=
    hSmooth.continuousOn.comp hCont.continuousOn hMap
  obtain ⟨q,v,hq,hv,hInv⟩ := dense_projected_pairs_preserve_rank
    (fun x=>fderiv ℝ (fun y : V=>‖y‖) (G x-c)) B A hB hA hNC P (coordinateDirections b j)
    u y hu (fun i=>(hy i).1) (fun i=>hP _ (hy i).2.1) hRank
  have hObs : DifferentiableOn ℝ (fun z=>‖G z-c‖) B :=
    (hN.differentiableOn (by norm_num)).comp (hCont.differentiableOn (by norm_num)) hMap
  refine ⟨⟨q,hq.1⟩,fun i=>⟨v i,(hv i).1⟩,j,hq.2,fun i=>⟨(hv i).2,?_⟩,hInv⟩
  have h₀ : (0:W)∈leafDomain B q W := by simpa [leafDomain] using hq.2
  have h₁ : (⟨P (v i),hIm (v i)⟩:W)∈leafDomain B q W := (hv i).2
  simpa only [Submodule.coe_zero,add_zero] using
    (const_on_flat_leaf (fun z=>‖G z-c‖) B hB hBc W hObs hFlat h₁ h₀)

#print axioms flat_leaf_dense_witness
end ProductFibres.FlatLeafDenseWitness
