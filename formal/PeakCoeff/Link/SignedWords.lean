import PeakCoeff.Link.PeakTransfer

/-! The ambient rotations may generate an infinite compact factor.
Every signed word nevertheless restricts to the same discrete action
on the peak space and retains its true (ambient) contraction ratio. -/
noncomputable section
namespace PeakLink
open PeakBridge
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (T : PeakSystem I V)

theorem letter_unit (i : I) : IsUnit (T.L i) := by
  have h := similarity_unit (A:=(T.L i).adjoint) (T.a_pos.trans_le (T.lower i))
    (by rw [PeakFlat.ScaledSimilarityClosure.adjointRatio,
      ContinuousLinearMap.adjoint_adjoint]; exact T.ratio i)
  rwa [← isUnit_star,ContinuousLinearMap.star_eq_adjoint]

def signed : Subgroup (V →L[ℝ] V)ˣ :=
  Subgroup.closure (Set.range (fun i => (letter_unit T i).unit))

theorem positive_to_signed {f : V →L[ℝ] V} (hf : f ∈ T.positive) :
    ∃ u ∈ signed T, u.val=f := by
  change f ∈ Submonoid.closure (Set.range T.L) at hf
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨i,rfl⟩ := hf
    exact ⟨_,Subgroup.subset_closure ⟨i,rfl⟩,rfl⟩
  | one => exact ⟨1,(signed T).one_mem,rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨u,hu,rfl⟩ := hf
    obtain ⟨v,hv,rfl⟩ := hg
    exact ⟨u*v,(signed T).mul_mem hu hv,rfl⟩

namespace Presentation
variable {T} (P : Presentation T G)

theorem signed_action {u : (V →L[ℝ] V)ˣ} (hu : u ∈ signed T) :
    ∃ g : G, (∀ x : peakSpace T, u.val x=(P.act g x:V)) ∧
      ∀ x : V, ‖u.val x‖=P.S.scale g*‖x‖ := by
  unfold signed at hu
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i,rfl⟩ := hu
    exact ⟨_,(P.lift_gen i).agrees,(P.lift_gen i).norm⟩
  | one => exact ⟨_,P.lift_one.agrees,P.lift_one.norm⟩
  | mul u v _ _ hu hv =>
    obtain ⟨a,ha,ha'⟩ := hu
    obtain ⟨b,hb,hb'⟩ := hv
    refine ⟨b*a,fun x => ?_,fun x => ?_⟩
    · change u.val (v.val x)=_
      rw [hb,ha,P.act_mul]
    · change ‖u.val (v.val x)‖=_
      rw [ha',hb',map_mul,mul_left_comm,← mul_assoc]
  | inv u _ hu =>
    obtain ⟨a,ha,ha'⟩ := hu
    have hl (x : V) : u.val ((u⁻¹).val x)=x := by
      change (u.val*(u⁻¹).val) x=_
      rw [Units.mul_inv]
      rfl
    have hr (x : V) : (u⁻¹).val (u.val x)=x := by
      change ((u⁻¹).val*u.val) x=_
      rw [Units.inv_mul]
      rfl
    refine ⟨a⁻¹,fun x => ?_,fun x => ?_⟩
    · have he := hr (P.act a⁻¹ x)
      rw [ha,← P.act_mul,inv_mul_cancel,P.act_one] at he
      exact he
    · have he := ha' ((u⁻¹).val x)
      rw [hl] at he
      rw [P.scale_inv]
      exact (inv_mul_cancel_left₀ (P.S.pos _).ne' _).symm.trans
        (congrArg ((P.S.scale a)⁻¹ * ·) he.symm)

end Presentation
end PeakLink
