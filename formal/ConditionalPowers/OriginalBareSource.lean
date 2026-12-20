import ConditionalPowers.OriginalSourceFamilies
import ConditionalPowers.OriginalCanonicalCodes
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Real
open scoped ENNReal
namespace ConditionalPowers.OriginalBareSource
open OriginalSourceFamilies OriginalCanonicalCodes RealStopGeometry BernoulliPrepend
/-- Raw finite self-similar systems in their own affine spans. In particular, a coding map, its recurrence, uniform clock/radius estimates and exact source measure are not structure fields. -/
structure Bare (F:Type) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  J:Type
  [finiteJ:Fintype J]
  [decJ:DecidableEq J]
  A:J→Type
  T:J→Type
  [fA:∀ j,Fintype (A j)]
  [mA:∀ j,MeasurableSpace (A j)]
  [singletonA:∀ j,MeasurableSingletonClass (A j)]
  [topA:∀ j,TopologicalSpace (A j)]
  [discA:∀ j,DiscreteTopology (A j)]
  [borelA:∀ j,BorelSpace (A j)]
  [neA:∀ j,Nonempty (A j)]
  [normT:∀ j,NormedAddCommGroup (T j)]
  [spaceT:∀ j,NormedSpace ℝ (T j)]
  [fdT:∀ j,FiniteDimensional ℝ (T j)]
  [mT:∀ j,MeasurableSpace (T j)]
  [borelT:∀ j,BorelSpace (T j)]
  [countT:∀ j,SecondCountableTopology (T j)]
  p:∀ j,Measure (A j)
  [pr:∀ j,IsProbabilityMeasure (p j)]
  positive:∀ j a,0<p j {a}
  L:∀ j,A j→T j→L[ℝ]T j
  b:∀ j,A j→T j
  ratio:∀ j,A j→ℝ
  pos:∀ j a,0<ratio j a
  small:∀ j a,ratio j a<1
  similarity:∀ j a x,‖L j a x‖=ratio j a*‖x‖
  span:∀ j,affineSpan ℝ (range (code (L j) (b j)))=⊤
  e:(∀ j,T j)≃L[ℝ]F
attribute [instance] Bare.finiteJ Bare.decJ Bare.fA Bare.mA Bare.singletonA Bare.topA Bare.discA Bare.borelA Bare.neA Bare.normT Bare.spaceT Bare.fdT Bare.mT Bare.borelT Bare.countT Bare.pr
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
set_option maxHeartbeats 1500000 in
def Bare.base (S:Bare F):Base F:=by
  classical
  let A:=S.A
  let L:=S.L
  let b:=S.b
  let ratio:=S.ratio
  have pos:=S.pos
  have small:=S.small
  let E:=fun i=>code (L i) (b i)
  let d:=fun i a=> - log (ratio i a)
  have dp (i) (a):0<d i a:=neg_pos.mpr (log_neg (pos _ _) (small _ _))
  let V:=1+∑ x:Sigma A,(d x.1 x.2)⁻¹
  have vp:0<V:=by dsimp [V];exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _=>(inv_pos.mpr (dp j.1 j.2)).le)
  have lower (i) (a):V⁻¹≤d i a:=by
    apply (inv_le_comm₀ vp (dp i a)).mpr
    have le: (d i a)⁻¹≤∑ x:Sigma A,(d x.1 x.2)⁻¹:=Finset.single_le_sum (f:=fun x:Sigma A=>(d x.1 x.2)⁻¹)
      (fun j _=>(inv_pos.mpr (dp j.1 j.2)).le) (Finset.mem_univ (⟨i,a⟩:Sigma A))
    dsimp [V];linarith
  let B:=∑ x:Sigma A,d x.1 x.2
  have nb:0≤B:=Finset.sum_nonneg fun j _=>(dp j.1 j.2).le
  have upper (i) (a):d i a≤B:=Finset.single_le_sum (f:=fun x:Sigma A=>d x.1 x.2)
    (fun j _=>(dp j.1 j.2).le) (Finset.mem_univ (⟨i,a⟩:Sigma A))
  have eq (i) (a) (x):‖L i a x‖=exp (-d i a)*‖x‖:=by
    have eqR:exp (-d i a)=ratio i a:=by dsimp only [d];rw [neg_neg,exp_log (show 0<ratio i a from S.pos i a)]
    rw [eqR];exact S.similarity i a x
  let q:=exp (-V⁻¹)
  have qsmall:q<1:=exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr vp))
  have fact (i):Continuous (E i) ∧ ∀ z,E i z=b i (z 0)+L i (z 0) (E i (OriginalCanonicalCodes.tail z)):=by
    letI:CompleteSpace (S.T i):=FiniteDimensional.complete ℝ _
    apply OriginalCanonicalCodes.system (L i) (b i) (exp_pos _).le qsmall
    intro a x;rw [eq];exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (lower i a))) (norm_nonneg _)
  have cont:Continuous (RealStopGeometry.eval E):=continuous_pi fun i=>(fact i).1.comp (continuous_apply i)
  have bounded:=isCompact_univ.exists_bound_of_continuousOn cont.continuousOn
  let R:=Classical.choose bounded
  have rad:=Classical.choose_spec bounded
  letI:∀ j,CompleteSpace (S.T j):=fun _=>FiniteDimensional.complete ℝ _
  exact { J:=S.J, A:=S.A, T:=S.T, p:=S.p, positive:=S.positive, L:=L, b:=b, E:=E,
          meas:=fun i=>(fact i).1.measurable, continuous:=cont, recurse:=fun i=>(fact i).2,
          d:=d, pad:=fun i=>Classical.choice (S.neA i), similar:=eq, lo:=V⁻¹, up:=B, R:=max R 0,
          lo_pos:=inv_pos.mpr vp, d_lo:=lower, up_nonneg:=nb, d_up:=upper, R_nonneg:=le_max_right _ _,
          radius:=fun z=>(rad z (mem_univ _)).trans (le_max_left _ _), span:=S.span,e:=S.e }
theorem Bare.raw (S:Bare F):S.base.raw=(addressLaw S.p).map (RealStopGeometry.eval (fun i=>code (S.L i) (S.b i))):=rfl
#print axioms Bare.raw
end ConditionalPowers.OriginalBareSource
