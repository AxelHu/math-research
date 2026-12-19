import ProductFibres.PinObservationCounting
import Mathlib.Tactic

/-! The external-pin dimension estimate follows from the actual flat leaf
certificates of the manuscript. This theorem does not supply the analytic
or measure-theoretic result that produces such a certificate at bad pins. -/
noncomputable section
namespace ProductFibres.ExternalPinBound
open Set Module MeasureTheory CoordinateNormalRank NormalRank
  FlatLeafDenseWitness DenseProjectedPairs PinObservationCounting
open scoped Topology NNReal
variable {T X V : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [StrictConvexSpace ℝ V]
variable {I ι : Type*} [Countable I] [Finite ι] {k : ℕ}

def FlatLeafCertificate (G : X→V) (c : V) (P : X→L[ℝ] X) (k : ℕ) : Prop :=
    ∃ (W : Submodule ℝ X) (B : Set X) (a : X),
      IsOpen B ∧ Convex ℝ B ∧ a∈B ∧ ContDiffOn ℝ 1 G B ∧
      (∀ x∈B,G x≠c) ∧ (∀ w∈W,P w=w) ∧ (∀ x,P x∈W) ∧
      (∀ x∈B,∀ w∈W,fderiv ℝ (fun z=>‖G z-c‖) x w=0) ∧
      (0<finrank ℝ (fderiv ℝ (fun w : W=>G (a+(w:X))-c) 0).range) ∧
      (k≤finrank ℝ (fderiv ℝ (fun w : W=>G (a+(w:X))-c) 0).range+1)

/-- Actual external-pin counting for all provided fixed or moving leaf
planes with zero-dimensional parameter sets. -/
theorem dimH_pins_with_flat_leaf_certificates
    (G : X→V) (basis : Basis ι ℝ V)
    (proj : I→T→X→L[ℝ] X) (hProj : ∀ i v,ContDiff ℝ 1 (fun t=>proj i t v))
    (S : I→Set T) (hS : ∀ i,dimH (S i)=0)
    (N : Set X) (hN : Dense N) (hNc : N.Countable)
    (hNorm : ContDiffOn ℝ 2 (fun y : V=>‖y‖) {y | y≠0}) (pins : Set V)
    (hCover : ∀ c∈pins,∃ i t,t∈S i ∧ FlatLeafCertificate G c (proj i t) k) :
    dimH pins≤((finrank ℝ V-k : ℕ) : ENNReal) := by
  let C := I × N × (Fin k→N)
  letI : Countable N := countable_coe_iff.mpr hNc
  let obs₀ (r : C) (_ : Fin k) (_ : T) := G r.2.1
  let obs₁ (r : C) (j : Fin k) (t : T) := G ((r.2.1:X)+proj r.1 t (r.2.2 j))
  refine dimH_of_countable_regular_observations (fun y : V=>‖y‖) obs₀ obs₁ basis
    (S ∘ Prod.fst) (fun r=>hS r.1) pins ?_
  intro c hc
  obtain ⟨i,t,ht,W,B,a,hB,hBc,ha,hG,hAvoid,hFix,hImg,hFlat,hR,hK⟩ := hCover c hc
  obtain ⟨q,v,j,hq,hv,hRank⟩ := flat_leaf_dense_witness G a c B N hN hB hBc
    ha hG hAvoid hNorm W (proj i t) hFix hImg hFlat hR hK basis
  let r : C := (i,q,v)
  refine ⟨r,t,j,ht,fun ℓ=>(hv ℓ).2.symm,?_⟩
  let U (ℓ : Fin k) := fderiv ℝ (fun y : V=>‖y‖) (obs₀ r ℓ t-c)
  let Y (ℓ : Fin k) := fderiv ℝ (fun y : V=>‖y‖) (obs₁ r ℓ t-c)
  have hNopen : IsOpen {y : V | y≠0} := isOpen_ne_fun continuous_id continuous_const
  have hd (x : X) (hx : x∈B) : HasStrictFDerivAt (fun y : V=>‖y‖)
      (fderiv ℝ (fun y : V=>‖y‖) (G x-c)) (G x-c) := by
    have hn : G x-c∈{y : V | y≠0} := sub_ne_zero.mpr (hAvoid x hx)
    exact ((hNorm _ hn).contDiffAt (hNopen.mem_nhds hn)).hasStrictFDerivAt (by norm_num)
  refine ⟨fun _=>0,fun ℓ=>fderiv ℝ (obs₁ r ℓ) t,U,Y,
    fun _=>hasStrictFDerivAt_const (G q) t,?_ ,fun ℓ=>hd q hq,
    fun ℓ=>hd _ (hv ℓ).1, hRank⟩
  intro ℓ
  let y := fun t' : T=>(q:X)+proj i t' (v ℓ)
  have hy : ContDiff ℝ 1 y := contDiff_const.add (hProj i (v ℓ))
  have hyB : y t∈B := (hv ℓ).1
  have h : ContDiffAt ℝ 1 (obs₁ r ℓ) t :=
    ((hG _ hyB).contDiffAt (hB.mem_nhds hyB)).comp t hy.contDiffAt
  exact h.hasStrictFDerivAt (by norm_num)

#print axioms dimH_pins_with_flat_leaf_certificates
end ProductFibres.ExternalPinBound
