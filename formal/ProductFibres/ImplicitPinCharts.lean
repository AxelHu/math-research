import ProductFibres.Charts
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Topology.Bases

/-! The chart step of the external-pin estimate. If the derivative in the eliminated
pin coordinates is invertible, the zero set is locally a Lipschitz graph. Countably
many such graphs over zero-dimensional external parameters cost only the free
pin-coordinate dimensions. -/
noncomputable section
namespace ProductFibres.ImplicitPinCharts
open MeasureTheory Set Filter Topology
open scoped NNReal
variable {X E F Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [EMetricSpace Y]
  {k : ℕ}

abbrev Free (X : Type*) (k : ℕ) := X × (Fin k →ℝ)

theorem exists_local_graph
    (f : Free X k × E→F) {u : Free X k × E} (h0 : f u=0)
    {D : Free X k × E→L[ℝ] F} (hd : HasStrictFDerivAt f D u)
    (hInv : (D ∘L ContinuousLinearMap.inr ℝ (Free X k) E).IsInvertible) :
    ∃ (N : Set (Free X k × E)) (S : Set (Free X k)) (g : Free X k→E) (C : ℝ≥0),
      N∈𝓝 u ∧ LipschitzOnWith C g S ∧
      ∀ q∈N,f q=0 → q.1∈S ∧ g q.1=q.2 := by
  let ψ := hd.implicitFunctionOfProdDomain hInv
  obtain ⟨C,S,hS,hLip⟩ := (hd.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv).exists_lipschitzOnWith
  let N : Set (Free X k × E) := {q | q.1∈S ∧ (f q=f u ↔ ψ q.1=q.2)}
  have H := hd.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv
  have hNs : ∀ᶠ q : Free X k × E in 𝓝 u,q.1∈S := continuous_fst.continuousAt hS
  refine ⟨N,S,ψ,C,hNs.and H,hLip,fun q hq hEq=>⟨hq.1,?_⟩⟩
  exact hq.2.mp (hEq.trans h0.symm)

theorem dimH_regular_zero_image
    [SecondCountableTopology X] [SecondCountableTopology E]
    [MeasurableSpace X] [BorelSpace X]
    (f : Free X k × E→F) (s : Set X) (hs : dimH s=0)
    (T : Set (Free X k × E))
    (hBase : ∀ u∈T,u.1.1∈s) (h0 : ∀ u∈T,f u=0)
    (hd : ∀ u∈T,∃ D : Free X k × E→L[ℝ] F, HasStrictFDerivAt f D u ∧
      (D ∘L ContinuousLinearMap.inr ℝ (Free X k) E).IsInvertible)
    (readout : Free X k × E→Y) {L : ℝ≥0} (hRead : LipschitzWith L readout) :
    dimH (readout '' T)≤k := by
  classical
  have hLocal (u : T) := exists_local_graph f (h0 u u.2) ((hd u u.2).choose_spec.1)
    ((hd u u.2).choose_spec.2)
  choose N S g C hN hG hSolve using hLocal
  obtain ⟨J,hJ,cover⟩ := TopologicalSpace.countable_cover_nhds
    (α:=T) (f:=fun u=>(fun x : T=>(x:Free X k × E)) ⁻¹' N u)
    (fun u=>continuous_subtype_val.continuousAt (hN u))
  letI : Countable J := Set.countable_coe_iff.mpr hJ
  let domain (u : J) : Set (Free X k) := (s ×ˢ Set.univ) ∩ S (u:T)
  let param (u : J) (q : Free X k) : Y := readout (q,g (u:T) q)
  have hParam (u : J) : ∃ K, LipschitzOnWith K (param u) (domain u) := by
    refine ⟨L * max 1 (C (u:T)),hRead.comp_lipschitzOnWith ?_⟩
    exact (LipschitzWith.id.lipschitzOnWith).prodMk ((hG (u:T)).mono inter_subset_right)
  have dim := ProductFibres.chart_union s hs domain param (fun _=>inter_subset_left) hParam
  refine (dimH_mono ?_).trans dim
  rintro _ ⟨q,hq,rfl⟩
  have hIn : (⟨q,hq⟩:T)∈⋃ u∈J,(fun x : T=>(x:Free X k × E)) ⁻¹' N u := by
    rw [cover]
    exact mem_univ _
  obtain ⟨u,hu,hqN⟩ := mem_iUnion₂.mp hIn
  obtain ⟨hqS,he⟩ := hSolve u q hqN (h0 q hq)
  refine mem_iUnion.mpr ⟨⟨u,hu⟩,q.1,⟨⟨hBase q hq,mem_univ _⟩,hqS⟩,?_⟩
  change readout (q.1,g u q.1)=readout q
  rw [he]

#print axioms exists_local_graph
#print axioms dimH_regular_zero_image
end ProductFibres.ImplicitPinCharts
