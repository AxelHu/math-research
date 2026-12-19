import ConditionalPowers.OriginalPotentialRow
import ConditionalPowers.OriginalGaussianTransition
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
set_option maxHeartbeats 1100000
open Set Finset MeasureTheory Real Metric
open scoped NNReal Classical RealInnerProductSpace
namespace ConditionalPowers.OriginalWeightedPotential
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
/-- Gaussian row budget for *unconditioned* products of actual stopped
cell masses and the next original conditional-mean potential. Valid
also on zero-mass parent tuples. There is no independent kernel or
abstract Gaussian-layer premise. -/
theorem step
    (L:∀ i,A i→T i→L[ℝ] T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i)
    (rec:∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d:∀ i,A i→ℝ) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (pad:∀ i,A i) (R:ℝ) (hR:0≤R) (hr:∀ z,‖eval code z‖≤R)
    (emb:(∀ i,T i)→L[ℝ]F) (l:ℕ) (hl:0<l) (J η:ℝ) (hJ:0<J) (hη:0<η) (hηl:η≤l) :
    ∃ α:ℝ,0<α ∧ ∃ C:ℝ,1≤C ∧ ∃ h:ℕ,0<h ∧ log C/((h:ℝ)*J)<η/4 ∧ ∃ q:ℕ,0<q ∧
      ∀ {k:ℕ} (P:F→L[ℝ]E k),Module.finrank ℝ P.ker=l →
      ∀ (ν:Measure (Addr A)) [IsFiniteMeasure ν] (a M:ℝ),
      let u:=(h:ℝ)*J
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
      let good:=univ.filter (fun j=>∀ (x:F),‖x‖=1 → P x=0 → ∀ t:ℝ,(θ j).real {w | |exp a*innerSL ℝ x (Z (Tm w))-t|≤(exp J)⁻¹}≤3/4)
      ∀ (par:Words A N→Words A N₀), (∀ x,par (G x)=W x) → ∀ y:P.ker,
        let p:=fun j=>ν.real (node j)
      let m:=fun (_:Fin q) t=>total (ProbabilityTheory.cond ν (W ⁻¹' {t})) Tm Z'
      let m':=fun (_:Fin q) t=>total (ProbabilityTheory.cond ν (G ⁻¹' {t})) Tm Z'
      (∑ w:Fin q→Words A N with (fun j=>par (w j))=v,(∏ j,ν.real (G ⁻¹' {w j}))*
        exp (-α*‖exp (a+u) • (y-normalizedPosition m' w)‖^2))≤
      C*exp (-((h:ℝ)*J*((l:ℝ)-η/3))*(if (q:ℝ)/2≤good.card then 1 else 0))*
        (∏ j,p j)*exp (-α*‖exp a • (y-normalizedPosition m v)‖^2) := by
  classical
  obtain ⟨α,hα,C,hC,h,hh,hl,q,hq,H⟩:=OriginalGaussianTransition.transition L b code rec d hL pad R hR hr emb l hl J η hJ hη hηl
  refine ⟨α,hα,C,hC,h,hh,hl,q,hq,?_⟩
  intro k P hd ν _ a M u hM N₀ N Nt h₀ hN ht v W node θ G Tm Z Z' good par hf y p m m'
  let σ:=exp (-u)
  have hσ:0<σ:=exp_pos _
  have eq:exp a/σ=exp (a+u):=by dsimp only [σ];rw [←exp_sub];congr 1;ring
  let B:=C*(if (q:ℝ)/2≤good.card then exp (-u*((l:ℝ)-η/3)) else 1)
  have Hg:=OriginalPotentialRow.row_step ν W (measurable_read _ _ _ _ _) G (measurable_read _ _ _ _ _) par hf Tm
    (measurable_read _ _ _ _ _) Z' v (exp a) σ α B hσ y (fun hn=>H P hd ν a M hM N₀ N Nt h₀ hN ht v hn _)
  have eB:B=C*exp (-((h:ℝ)*J*((l:ℝ)-η/3))*(if (q:ℝ)/2≤good.card then 1 else 0)):=by
    dsimp only [B,u];by_cases hg:(q:ℝ)/2≤good.card
    · simp [hg,neg_mul]
    · simp [hg]
  rw [eq,eB] at Hg
  convert Hg using 1
  all_goals first | rfl | (apply sum_congr ?_ (fun _ _=>rfl);ext w;simp)
#print axioms step
end ConditionalPowers.OriginalWeightedPotential
