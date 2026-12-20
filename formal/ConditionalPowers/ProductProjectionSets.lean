import ConditionalPowers.ProductProjection
import ConditionalPowers.ProjectedSetConclusion

/-! Product witnesses chosen after a dimension threshold. The same
argument gives exact set dimension from an upper bound. -/

noncomputable section
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace ConditionalPowers.ProductProjection
open ProjectedSetInputs ProjectedSetTransfer ProjectedSetConclusion
  SchubertReadout ProjectionExceptionalSet FibreMeasure

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z]
  [HasBesicovitchCovering Z] [StandardBorelSpace Z]
  {k m q : ℕ} {S : Set Z} {t u : ℝ}

/-- Each factor uses the affine span of its attractor. -/
def full (a : Model k q S u) : Prop :=
  letI := a.finI
  letI := a.groupT
  letI := a.normT
  (∀ i, affineSpan ℝ (Set.range (a.code i)) = ⊤) ∧ IsPreconnected a.U

/-- The actual image has positive mass inside S. Its local dimension is
therefore a lower bound on the set dimension, independently of projection. -/
theorem witness_from_product (hk : 0 < k) (hku : (k : ℝ) < u)
    (basis : Module.Basis (Fin m) ℝ Z) (data : Model k q S u) (hdata : full data) :
    ENNReal.ofReal u ≤ dimH S ∧ Witness m k q S u := by
  classical
  obtain ⟨I,Letters,T,F,ι,p,hp,L,b,code,hE,rec,d,hd,hL,coded,e,G,mG,U,oU,analytic,upper,attained,
    V,whole,all,h,hw,pos,source,dim,joint,hl,hex,hlJ,hexJ,low,minD,minJ,s,
    sourceED,imageED,A,hsub,hA,hpos⟩ := data
  obtain ⟨hu,law,_⟩ :=
    measure_and_approximant hk p hp L b code hE rec d hd hL coded e basis G mG U oU
      analytic upper attained V whole all h hw pos u hku source dim joint hl hex hlJ hexJ
      low minD minJ s hdata.1 hdata.2 sourceED imageED
  have hlower := (mass_lower _ imageED hpos.ne').trans (dimH_mono hsub)
  let ρ := (((BernoulliPrepend.addressLaw p).map (RealStopGeometry.eval code)).restrict U).map G
  exact ⟨hlower,hu,ρ,inferInstance,A,hsub,hA,hpos,law⟩

/-- It suffices to produce a model above each threshold below t.
Only an upper bound on the set dimension is assumed. The models may
use different products and alphabets, with common rank q+k. -/
theorem set_of_products (hk : 0 < k) (hkt : (k : ℝ) < t)
    (hs : dimH S ≤ ENNReal.ofReal t) (basis : Module.Basis (Fin m) ℝ Z)
    (models : ∀ a : ℝ, (k : ℝ) ≤ a → a < t →
      ∃ u, a < u ∧ ∃ data : Model k q S u, full data) :
    dimH S = ENNReal.ofReal t ∧ t ≤ ((q+k : ℕ) : ℝ) ∧
    Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (conclusion k S) ∧
    dimH (exceptional k (conclusion k S)) ≤
      ((k*(m-k)+k-⌈t⌉₊ : ℕ) : ℝ≥0∞) := by
  have step (a : ℝ) (ha : (k : ℝ) ≤ a) (hat : a < t) :
      ∃ u, a < u ∧ ENNReal.ofReal u ≤ dimH S ∧ Witness m k q S u := by
    obtain ⟨u,hu,data,hdata⟩ := models a ha hat
    exact ⟨u,hu,witness_from_product hk (ha.trans_lt hu) basis data hdata⟩
  have heq : dimH S = ENNReal.ofReal t := by
    apply le_antisymm hs
    by_contra! h
    obtain ⟨a,ha,ha'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
    have hat : (a : ℝ) < t := lt_of_not_ge fun h' => ha'.not_ge (by
      rw [ENNReal.coe_nnreal_eq]
      exact ENNReal.ofReal_le_ofReal h')
    obtain ⟨u,hu,hlower,_⟩ := step (max (k : ℝ) a) (le_max_left ..) (max_lt hkt hat)
    apply ha.not_ge
    rw [ENNReal.coe_nnreal_eq]
    exact (ENNReal.ofReal_le_ofReal ((le_max_right ..).trans hu.le)).trans hlower
  have approx (a : ℝ) (ha : (k : ℝ) ≤ a) (hat : a < t) :
      ∃ u, a < u ∧ Witness m k q S u := by
    obtain ⟨u,hu,_,hw⟩ := step a ha hat
    exact ⟨u,hu,hw⟩
  obtain ⟨ht,h,_⟩ := transfer hkt heq approx
  have h' : Covered k (k*(m-k)+k-⌈t⌉₊) (k*(m-k)-q) (conclusion k S) :=
    weaken h le_rfl (fun _ _ hK => restrict_to_image hK)
  have hceil : ⌈t⌉₊ ≤ q+k := Nat.ceil_le.mpr ht
  exact ⟨heq,ht,h',bound h' (by omega)⟩

end ConditionalPowers.ProductProjection
