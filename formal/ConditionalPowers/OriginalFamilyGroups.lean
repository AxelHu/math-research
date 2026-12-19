import ConditionalPowers.OriginalSourceFamilies
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
namespace ConditionalPowers.OriginalSourceFamilies
open RealStopGeometry BernoulliPrepend TransferStops
variable {F:Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Flatten a finite list of heterogeneous true systems into a single system exactly as required by the moving-pin test. All uniform bounds are constructed, even for an empty finite list. -/
def Base.combine {I:Type} [Fintype I] [DecidableEq I] (P:I→Base F):Base (I→F):=by
  classical
  let J:=Sigma (fun i=>(P i).J)
  let T:=fun q:J=>(P q.1).T q.2
  let E:=fun q:J=>(P q.1).E q.2
  let D:=1+∑ i,(P i).lo⁻¹
  have dp:0<D:=add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _=>(inv_pos.mpr (P i).lo_pos).le)
  have dmin (i:I):D⁻¹≤(P i).lo:=by
    apply (inv_le_comm₀ dp (P i).lo_pos).mpr
    have h:(P i).lo⁻¹≤∑ j,(P j).lo⁻¹:=Finset.single_le_sum (f:=fun j=>(P j).lo⁻¹) (fun j _=>(inv_pos.mpr (P j).lo_pos).le) (Finset.mem_univ i)
    dsimp [D];linarith
  have dmax (i:I):(P i).up≤∑ j,(P j).up:=Finset.single_le_sum (f:=fun j=>(P j).up) (fun j _=>(P j).up_nonneg) (Finset.mem_univ i)
  have rs (i:I):(P i).R≤∑ j,(P j).R:=Finset.single_le_sum (f:=fun j=>(P j).R) (fun j _=>(P j).R_nonneg) (Finset.mem_univ i)
  letI:∀ q:J,CompleteSpace (T q):=fun _=>FiniteDimensional.complete ℝ _
  refine {
    J:=J
    A:=fun q=>(P q.1).A q.2
    T:=T
    p:=fun q=>(P q.1).p q.2
    positive:=fun q=>(P q.1).positive q.2
    L:=fun q=>(P q.1).L q.2
    b:=fun q=>(P q.1).b q.2
    E:=E
    meas:=fun q=>(P q.1).meas q.2
    continuous:=?_
    recurse:=fun q=>(P q.1).recurse q.2
    d:=fun q=>(P q.1).d q.2
    pad:=fun q=>(P q.1).pad q.2
    similar:=fun q=>(P q.1).similar q.2
    lo:=D⁻¹
    up:=∑ i,(P i).up
    R:=∑ i,(P i).R
    lo_pos:=inv_pos.mpr dp
    d_lo:=fun q a=>(dmin _).trans ((P q.1).d_lo q.2 a)
    up_nonneg:=Finset.sum_nonneg fun i _=>(P i).up_nonneg
    d_up:=fun q a=>((P q.1).d_up q.2 a).trans (dmax _)
    R_nonneg:=Finset.sum_nonneg fun i _=>(P i).R_nonneg
    radius:=?_
    span:=fun q=>(P q.1).span q.2
    e:=OriginalGroupedSources.group (fun i=>(P i).e) }
  · have part (i:I):Continuous (fun z:Addr (fun q:J=>(P q.1).A q.2)=>fun j:(P i).J=>z ⟨i,j⟩):=continuous_pi fun j=>continuous_apply (⟨i,j⟩:J)
    exact continuous_pi fun q=>(continuous_apply q.2).comp ((P q.1).continuous.comp (part q.1))
  · intro z;apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun i _=>(P i).R_nonneg)).mpr;intro q
    exact (norm_le_pi_norm (eval (P q.1).E (fun j=>z ⟨q.1,j⟩)) q.2).trans (((P q.1).radius _).trans (rs _))
variable [MeasurableSpace F] [BorelSpace F]
theorem Base.combine_law {I:Type} [Fintype I] [DecidableEq I] (P:I→Base F):
    (Base.combine P).inSpace=Measure.pi fun i=>(P i).inSpace:=by
  exact OriginalGroupedSources.law (fun i=>(P i).p) (fun i=>(P i).E) (fun i=>(P i).meas) (fun i=>(P i).e)
#print axioms Base.combine_law
end ConditionalPowers.OriginalSourceFamilies
