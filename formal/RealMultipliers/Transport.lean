import RealMultipliers.Transfer

/-! The original positive words supply all the hypotheses used in the normalized argument. -/

noncomputable section
open Filter Set Topology Function

namespace RealMultipliers

/-- The image of each positive word is relatively compact in the domain. -/
def CompactImages (Ω : Set ℂ) (T : Set (ℂ → ℂ)) : Prop :=
  ∀ g ∈ T, ∃ K : Set ℂ, IsCompact K ∧ K ⊆ Ω ∧ MapsTo g Ω K

variable {Ω U : Set ℂ} {T : Set (ℂ → ℂ)} {h k : ℂ → ℂ} {a : ℝ}
  {g G : ℂ → ℂ}

namespace Chart
variable (C : Chart Ω U h k)
include C

theorem transport_hol (hg : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω Ω)
    (he : ∀ z ∈ Ω, G (h z) = h (g z)) : AnalyticOnNhd ℂ G U := by
  apply AnalyticOnNhd.congr C.target ((C.hol.comp hg hm).comp C.inv C.backward)
  intro w hw
  exact (he (k w) (C.backward hw)).symm.trans (congrArg G (C.right hw))

theorem transport_deriv (hg : AnalyticOnNhd ℂ g Ω) (hm : MapsTo g Ω Ω)
    (he : ∀ z ∈ Ω, G (h z) = h (g z)) {z : ℂ} (hz : z ∈ Ω) :
    deriv G (h z) * deriv h z = deriv h (g z) * deriv g z := by
  have e : G ∘ h =ᶠ[𝓝 z] h ∘ g := (C.source.eventually_mem hz).mono fun _ ht => he _ ht
  have hd := ((C.transport_hol hg hm he _ (C.forward hz)).differentiableAt.hasDerivAt.comp z
    (C.hol _ hz).differentiableAt.hasDerivAt).deriv
  have hd' := ((C.hol _ (hm hz)).differentiableAt.hasDerivAt.comp z
    (hg _ hz).differentiableAt.hasDerivAt).deriv
  exact hd.symm.trans (e.deriv_eq.trans hd')

theorem transport_system (A : System Ω T) (K : CompactImages Ω T) :
    System U (transported Ω T h) := by
  refine ⟨C.target, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hU : h '' Ω = U :=
      Subset.antisymm C.forward.image_subset (fun y hy => ⟨k y, C.backward hy, C.right hy⟩)
    rw [← hU]
    exact A.conn.image _ C.hol.continuousOn
  · rintro G W ⟨g, hg, eg⟩ ⟨w, hw, ew⟩
    refine ⟨g ∘ w, A.comp hg hw, fun z hz => ?_⟩
    rw [comp_apply, ew z hz, eg _ (A.maps hw hz), comp_apply]
  · rintro G ⟨g, hg, eg⟩ y hy
    have e := eg _ (C.backward hy)
    rw [C.right hy] at e
    rw [e]
    exact C.forward (A.maps hg (C.backward hy))
  · rintro G ⟨g, hg, eg⟩
    exact C.transport_hol (A.hol hg) (A.maps hg) eg
  · rintro G ⟨g, hg, eg⟩ x hx y hy e
    have ex := eg _ (C.backward hx)
    have ey := eg _ (C.backward hy)
    rw [C.right hx] at ex
    rw [C.right hy] at ey
    have e' := C.left.injOn (A.maps hg (C.backward hx)) (A.maps hg (C.backward hy))
      (ex.symm.trans (e.trans ey))
    exact C.right.injOn hx hy (A.inj hg (C.backward hx) (C.backward hy) e')
  · rintro G ⟨g, hg, eg⟩ x hx hzero
    have hd := C.transport_deriv (A.hol hg) (A.maps hg) eg (C.backward hx)
    rw [C.right hx, hzero, zero_mul] at hd
    exact mul_ne_zero (C.nonzero (A.maps hg (C.backward hx))) (A.reg hg (C.backward hx)) hd.symm
  · rintro G ⟨g, hg, eg⟩
    obtain ⟨J, hJ, hsub, hm⟩ := K g hg
    have hb := (hJ.image_of_continuousOn (C.hol.continuousOn.mono hsub)).isBounded
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hb
    refine ⟨M, fun x hx => hM _ ⟨g (k x), hm (C.backward hx), ?_⟩⟩
    exact (eg _ (C.backward hx)).symm.trans (congrArg G (C.right hx))
  · rintro G ⟨g, hg, eg⟩
    obtain ⟨z, hz, hfix, him⟩ := A.fixed hg
    refine ⟨h z, C.forward hz, (eg _ hz).trans (congrArg h hfix), ?_⟩
    have hd := C.transport_deriv (A.hol hg) (A.maps hg) eg hz
    rw [hfix, mul_comm (deriv h z)] at hd
    rw [mul_right_cancel₀ (C.nonzero hz) hd, him]

theorem from_linearization (A : System Ω T) (K : CompactImages Ω T)
    {p : ℂ} (hp : p ∈ Ω) (horigin : h p = 0) (hmoves : ∃ b ∈ T, b p ≠ p)
    (ha : a ≠ 0) (hsmall : ‖a‖ < 1)
    (hl : ∃ f ∈ T, ∀ z ∈ Ω, h (f z) = (a : ℂ) * h z) :
    ConjugateHomothetic Ω T ∨ InvariantCurve Ω T := by
  apply C.dichotomy (a := a) (fun _ hg => A.maps hg)
  refine ⟨C.transport_system A K, horigin ▸ C.forward hp, ha, hsmall, ?_, ?_⟩
  · obtain ⟨f, hf, hlin⟩ := hl
    refine ⟨h ∘ f ∘ k, C.representative hf, fun y hy => ?_⟩
    exact (hlin _ (C.backward hy)).trans (congrArg ((a : ℂ) * ·) (C.right hy))
  · obtain ⟨b, hb, hne⟩ := hmoves
    refine ⟨h ∘ b ∘ k, C.representative hb, ?_⟩
    rw [← horigin, comp_apply, comp_apply, C.left hp]
    exact fun he => hne (C.left.injOn (A.maps hb hp) hp he)

end Chart
end RealMultipliers
