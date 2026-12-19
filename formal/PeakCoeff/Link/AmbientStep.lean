import PeakCoeff.Link.StoppedGap

/-! The generated clock has a genuine ambient step. Two positive words
at consecutive times realize it as a quotient. Every such lift gives
the same peak set because on that set the transverse error vanishes. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

structure Step (U : V →L[ℝ] V) : Prop where
  agrees : ∀ x : peakSpace T, U x=(P.act P.step x : V)
  norm : ∀ x : V, ‖U x‖=P.S.scale P.step*‖x‖

theorem exists_step : ∃ U, P.Step U ∧ ∃ f ∈ T.positive, IsUnit f ∧ f*U ∈ T.positive := by
  obtain ⟨D,hD⟩ := P.C.saturate
  obtain ⟨f,hf⟩ := P.lift_exists (hD (P.step^D) (P.time_step D).ge)
  obtain ⟨g,hg⟩ := P.lift_exists
    (hD (P.step*P.step^D) (by rw [P.C.time_mul,P.step_time,P.time_step]; omega))
  have hi : IsUnit f := by
    have h := similarity_unit (A:=f.adjoint) (P.S.pos (P.step^D))
      (by rw [PeakFlat.ScaledSimilarityClosure.adjointRatio,
        ContinuousLinearMap.adjoint_adjoint]; exact hf.norm)
    rwa [← isUnit_star,ContinuousLinearMap.star_eq_adjoint]
  let U := (↑(hi.unit⁻¹) : V →L[ℝ] V)*g
  have he : f*U=g := by
    change hi.unit.val*(↑(hi.unit⁻¹)*g)=g
    rw [← mul_assoc,Units.mul_inv,one_mul]
  have hU (x : V) : f (U x)=g x := congrArg (fun l : V →L[ℝ] V => l x) he
  refine ⟨U,⟨fun x => ?_,fun x => ?_⟩,f,hf.positive,hi,by rw [he]; exact hg.positive⟩
  · have ht : f (U x)=f (P.act P.step x) := by
      rw [hU,hg.agrees,hf.agrees,P.act_mul]
    have hu : f (U x-(P.act P.step x:V))=0 := by rw [map_sub,ht,sub_self]
    have hn := congrArg norm hu
    rw [hf.norm,norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hn).resolve_left (P.S.pos _).ne'))
  · have h := congrArg norm (hU x)
    rw [hf.norm,hg.norm,map_mul,mul_comm (P.S.scale P.step),mul_assoc] at h
    exact mul_left_cancel₀ (P.S.pos _).ne' h

variable {U : V →L[ℝ] V}

theorem pow_agrees (hU : P.Step U) (n : ℕ) (x : peakSpace T) :
    (U^n) x = (P.act (P.step^n) x : V) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,P.act_one]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ,P.act_mul]
    change U ((U^n) x)=_
    rw [ih,hU.agrees]

theorem pow_norm (hU : P.Step U) (n : ℕ) (x : V) :
    ‖(U^n) x‖=P.S.scale (P.step^n)*‖x‖ := by
  induction n with
  | zero => rw [pow_zero,pow_zero,map_one,one_mul]; rfl
  | succ n ih =>
    rw [pow_succ',pow_succ',map_mul,mul_assoc]
    change ‖U ((U^n) x)‖=_
    rw [hU.norm,ih]

theorem pow_center (hU : P.Step U) (n : ℕ) (v : peakSpace T) :
    (U^n) (P.center (P.step^n) v)=v := by
  rw [center,P.pow_agrees hU,← P.act_mul,inv_mul_cancel,P.act_one]

theorem peak_characterization (hU : P.Step U) (v : peakSpace T) :
    P.Peak v ↔ v≠0 ∧ ∃ (x : ℕ → V) (N : ℕ → ℕ), T.Extremal x ∧
      Tendsto N atTop atTop ∧ Tendsto (fun n => (U^(N n)) (x n)) atTop (𝓝 (v:V)) := by
  constructor
  · intro hv
    refine ⟨hv.1,_,id,P.universal_peak hv P.step_large,tendsto_id,?_⟩
    simp only [id_eq,P.pow_center hU,tendsto_const_nhds]
  · rintro ⟨hne,x,N,hx,hn,ht⟩
    refine ⟨hne,x,fun j => P.step^(N j),hx,P.step_large.comp hn,?_⟩
    apply (tendsto_iff_norm_sub_tendsto_zero.mp ht).congr
    intro n
    rw [← P.pow_norm hU,map_sub,P.pow_center hU]

end PeakLink.Presentation
