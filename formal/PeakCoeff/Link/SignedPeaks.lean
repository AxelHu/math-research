import PeakCoeff.Link.SignedWords
import PeakCoeff.Link.PeakCount

/-! Independence of the chosen unit-time similarity, even among all
ambient signed words with the correct ratio. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : PeakSystem I V}
  (P : Presentation T G)

theorem signed_exists :
    ∃ U ∈ signed T, P.Step U.val := by
  obtain ⟨U,hU,f,hf,_,hfU⟩ := P.exists_step
  obtain ⟨u,hu,rfl⟩ := positive_to_signed T hf
  obtain ⟨w,hw,he⟩ := positive_to_signed T hfU
  refine ⟨u⁻¹*w,(signed T).mul_mem ((signed T).inv_mem hu) hw,?_⟩
  have h : (u⁻¹*w).val=U := by
    change (u⁻¹).val*w.val=U
    rw [he,← mul_assoc,Units.inv_mul,one_mul]
  rwa [h]

theorem unit_time {g : G} (h : P.S.scale g=P.S.scale P.step) : P.C.time g=1 := by
  rcases le_or_gt (P.C.time g) 0 with hl|hl
  · have hh := P.antitone g 1 (hl.trans P.C.time_one.ge)
    rw [map_one,h] at hh
    exact (P.step_lt.not_ge hh).elim
  by_contra hn
  have hh := P.antitone (P.step^2) g (by rw [P.time_step]; omega)
  rw [h,map_pow,sq] at hh
  exact (mul_lt_of_lt_one_right (P.S.pos P.step) P.step_lt).not_ge hh

def rebase (g : G) (ht : P.C.time g=1) : Presentation T G :=
  {P with
    step := g
    step_time := ht
    step_lt := (P.scale_of_time (ht.trans P.step_time.symm)).trans_lt P.step_lt}

theorem signed_iff [Nontrivial V] {U : (V →L[ℝ] V)ˣ} (hU : U ∈ signed T)
    (h : ∀ x, ‖U.val x‖=P.S.scale P.step*‖x‖) {v : V} :
    v ∈ ambientPeaks T.F T.θ U.val ↔ ∃ u, P.Peak u ∧ (u:V)=v := by
  obtain ⟨g,hg,hr⟩ := P.signed_action hU
  obtain ⟨x,hx⟩ := exists_ne (0:V)
  have he := mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) ((hr x).symm.trans (h x))
  let Q := P.rebase g (P.unit_time he)
  have hQ : Q.Step U.val := ⟨hg,hr⟩
  exact Q.ambient_iff hQ

theorem step_independent [Nontrivial V] {U W : (V →L[ℝ] V)ˣ}
    (hU : U ∈ signed T) (hW : W ∈ signed T)
    (h : ∀ x, ‖U.val x‖=P.S.scale P.step*‖x‖)
    (h' : ∀ x, ‖W.val x‖=P.S.scale P.step*‖x‖) :
    ambientPeaks T.F T.θ U.val = ambientPeaks T.F T.θ W.val := by
  ext v
  exact (P.signed_iff hU h).trans (P.signed_iff hW h').symm

end PeakLink.Presentation
