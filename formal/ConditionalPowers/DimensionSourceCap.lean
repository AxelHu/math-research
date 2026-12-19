import ConditionalPowers.CompactFrameProducts
import Mathlib.Tactic
noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Set Metric Real
open scoped Classical
namespace ConditionalPowers.DimensionSourceCap
open OrdinaryStop TransferStops BernoulliPrepend RealStopTree StoppedAffineProduct RealStopGeometry
  EntropyObservations BlockGridGeometry CompactFrameProducts NormalizedWordOperator

variable {Z J:Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [MeasurableSpace Z]
  [Fintype J] [DecidableEq J]
/-- Exactly the external uniform linear-projection entropy input from
the product setup: ordinary **unconditioned** observations of the original
law, on compact families above a strict dimension threshold. No stopped
word, deletion, parent, ball, or conditional estimate occurs here. -/
def UniformGridInput (ξ:Measure Z) (dim:(Z→L[ℝ](J→ℝ))→ℝ) : Prop :=
  ∀ D : Set (Z→L[ℝ](J→ℝ)),IsCompact D → ∀ s:ℝ,0≤s → (∀ P∈D,s<dim P) →
    ∃ t A₀ l₀:ℝ,s<t ∧ ∀ l:ℝ,0<l → l₀≤l → ∃ K:ℕ,∀ Q∈D,
      t*l-A₀≤entropy ξ (fun x=>observe K (exp l • Q x))

variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
  [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]

theorem from_dimension (p : ∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)]
    (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i) (hE : ∀ i,Measurable (code i))
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {bmin : ℝ} (hmin : 0<bmin) (hd : ∀ i a,bmin≤d i a)
    (pad : ∀ i,A i) (R : ℝ) (hR : 0≤R) (hr : ∀ z,‖eval code z‖≤R)
    (D : Set ((∀ i,T i)→L[ℝ](J→ℝ))) (hD : IsCompact D) (s radius:ℝ) (hs:0≤s)
    (dim:((∀ i,T i)→L[ℝ](J→ℝ))→ℝ) (hDim:∀ P∈D,s<dim P)
    (hinv:∀ P F,F∈closure (frames L d pad) → dim (P.comp F)=dim P) :
    let μ:=addressLaw p
    let ξ:=μ.map (eval code)
    UniformGridInput ξ dim →
    ∃ γ:ℝ,0<γ ∧ ∃ Cdel Cball:ℝ,0≤Cdel ∧ 0≤Cball ∧ ∀ M:ℝ,1≤M →
      ∃ τ:Measure (∀ i,T i),IsFiniteMeasure τ ∧ τ≤ξ ∧ 1-τ.real univ≤Cdel*M^(-γ) ∧
        ∀ P∈D,∀ y:J→ℝ,(τ.map P).real (closedBall y (radius/M))≤Cball*M^(-s) := by
  classical
  intro μ ξ hGrid
  let C:=closure (frames L d pad)
  obtain ⟨t,A₀,l₀,hst,hRaw⟩:=hGrid (compose D C)
    (CompactFrameProducts.compact D C hD (NormalizedWordOperator.compact L d pad hL)) s hs
    (test dim D C hDim hinv)
  apply CompactSourceCap.from_uniform_entropy p L b code hE rec d hL hmin hd pad R hR hr D hD s t A₀ l₀ radius hs hst
  intro l hl h₀ m N W
  obtain ⟨K,hK⟩:=hRaw l hl h₀
  refine ⟨K,?_⟩
  intro Q hQ n w v
  let F:=op L (m^n) (N n) pad w.val
  have hF : F∈C := live μ L d pad m (one_le_exp hl.le) N _ n w
  have h := hK (Q.comp F) (mem hQ hF)
  let f:=fun x:(∀ i,T i)=>observe (J:=J) K (exp l • (Q.comp F) x)
  have hf : Measurable f := (observe_measurable K).comp (measurable_const.smul (Q.comp F).continuous.measurable)
  have hE' : Measurable (eval code) := measurable_pi_lambda _ fun i=>(hE i).comp (measurable_pi_apply i)
  have heq:=entropy_map_observation μ (eval code) f hE' hf
  exact h.trans_eq heq
#print axioms from_dimension
end ConditionalPowers.DimensionSourceCap
