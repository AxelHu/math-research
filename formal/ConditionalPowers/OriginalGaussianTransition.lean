import ConditionalPowers.BlockSmoothingChoice
import ConditionalPowers.OriginalIncrementLaw
import ConditionalPowers.ActualBlockUpdate
import ConditionalPowers.OriginalConditionalBlock
import ConditionalPowers.ActualBlockSpread
import ConditionalPowers.TerminalWordDiameter
import ConditionalPowers.PhysicalJointRows
import ConditionalPowers.CompactKernelFrame
import Mathlib.Tactic
noncomputable section
open Set Finset MeasureTheory Real Metric
open scoped NNReal Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalGaussianTransition
open OrdinaryStop TransferStops StoppedAffineProduct RealStopGeometry PhysicalJointRows ActualBlockCenters
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
  [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]
  {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
local instance kernelComplete {k:ℕ} (P:F→L[ℝ]E k):CompleteSpace P.ker:=by
  letI : CompleteSpace F:=FiniteDimensional.complete ℝ F
  exact P.isClosed_ker.isComplete.completeSpace_coe

open ActualBlockUpdate
open UniformCopyStep NormalizedCopies
/-- The original Gaussian step inside Proposition 3.1. First choose
uniform constants, then a full number of time blocks, then the copy count.
The test runs on the genuine conditioned transitions for independent
copies in the same cell. Empty descendants are zeroed, not counted as
additional good nodes. The block step satisfies the later offset loss. -/
theorem transition
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) (l:ℕ) (hl:0<l) (J η:ℝ) (hJ:0<J) (hη:0<η) (hηl:η≤l) :
    ∃ α:ℝ,0<α ∧ ∃ C:ℝ,1≤C ∧ ∃ h:ℕ,0<h ∧ log C/((h:ℝ)*J)<η/4 ∧ ∃ q:ℕ,0<q ∧
      ∀ {k:ℕ} (P:F→L[ℝ]E k),Module.finrank ℝ P.ker=l →
      ∀ (ν:Measure (Addr A)) [IsFiniteMeasure ν] (a M:ℝ),
      let u:=(h:ℝ)*J
      let σ:=exp (-u)
      exp (a+u)≤M → ∀ (N₀ N Nt:I→ℕ) (h₀:∀ i x,a≤elapsed (d i) x (N₀ i))
        (hN:∀ i x,a+u≤elapsed (d i) x (N i)) (ht:∀ i x,log M≤elapsed (d i) x (Nt i))
        (v:Fin q→Words A N₀),
      let W:=read d (fun _=>a) N₀ h₀ pad
      let node:=fun j=>W ⁻¹' {v j}
      let θ:=fun j=>ProbabilityTheory.cond ν (node j)
      let G:=read d (fun _=>a+u) N hN pad
      let Tm:=read d (fun _=>log M) Nt ht pad
      let Z:=fun w=>emb (shift L b Nt pad w)
      let Z':=fun w=>P.ker.orthogonalProjection (Z w)
      let p:=fun j=>row (θ j) G Tm
      let z:=fun j=>inc (θ j) G Tm Z' (exp a)
      let good:=univ.filter (fun j=>∀ (x:F),‖x‖=1 → P x=0 → ∀ t:ℝ,(θ j).real {w | |exp a*innerSL ℝ x (Z (Tm w))-t|≤(exp J)⁻¹}≤3/4)
      (∀ j,ν (node j)≠0) → ∀ y:P.ker,
      (∑ w:Fin q→Words A N,(∏ j,p j (w j))*exp (-α*dist y (normalizedPosition z w)^2/σ^2))≤
        C*(if (q:ℝ)/2≤good.card then exp (-u*((l:ℝ)-η/3)) else 1)*exp (-α*‖y‖^2) := by
  classical
  let ε:=η/3
  have hε:0<ε:=by dsimp [ε];positivity
  have hεl:ε≤l:=by dsimp [ε];linarith
  let κ:=((exp J)⁻¹)^2/8
  have hκ:0<κ:=by dsimp [κ];positivity
  let D:=max 1 (4*‖emb‖*R)
  have hD:0<D:=zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨m,hm,hgeo,h,hh,hres,hs₂,hloss,Rf,hRf,hfreq,q,hq,hcount⟩:=BlockSmoothingChoice.choose
    l hl D J ε η κ hD hJ hε hη hκ
  let C:=cost l D κ ε m
  let α:=rate l D ε
  have hα:0<α:=by dsimp [α,rate,beta];positivity
  have hC:1≤C:=(le_add_of_nonneg_right (by positivity:0≤2*(l:ℝ))).trans (le_max_left ..)
  refine ⟨α,hα,C,hC,h,hh,hloss,q,hq,?_⟩
  intro k P hdim ν _ a M u σ hM N₀ N Nt h₀ hN ht v W node θ G Tm Z Z' p z good hn y
  let s:ℝ≥0:=⟨σ,(exp_pos _).le⟩
  have hs:0<s:=by exact_mod_cast (exp_pos (-u))
  have hdrem:(4*‖emb‖*R*exp (-u))^2≤κ:=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (le_max_right 1 (4*‖emb‖*R)) (exp_pos _).le) 2).trans hres
  have H (j:Fin q):=OriginalIncrementLaw.law ν L b code rec d hL pad R hR hr emb P a u J M
    (by dsimp [u];positivity) hM N₀ N Nt h₀ hN ht hdrem (v j) (hn j)
  have Hstep:=UniformCopyStep.step l hdim hl D κ ε m hD hκ hε hεl hm hgeo s hs hs₂
    Rf hRf hfreq q hq hcount p z (fun j=>(H j).1) (fun j=>(H j).2.1)
    (fun j i=>((H j).2.2.1 i).trans (le_max_right ..)) (fun ξ j=>(H j).2.2.2.1 ξ) good
    (fun ξ j hj=>(H j).2.2.2.2 (mem_filter.mp hj).2 ξ) y
  have ep:(σ:ℝ)^((l:ℝ)-ε)=exp (-u*((l:ℝ)-η/3)):=by rw [Real.rpow_def_of_pos (exp_pos _)];simp only [log_exp,ε]
  change _≤C*(if (q:ℝ)/2≤good.card then σ^((l:ℝ)-ε) else 1)*_ at Hstep
  rwa [ep] at Hstep
#print axioms transition
end ConditionalPowers.OriginalGaussianTransition
