import PeakCoeff.Link.PeakCount

/-! Positive and negative frequencies represent distinct orbits.
Their pairing forces an even count, the factor relevant to the
finite-order coefficient. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology Set MeasureTheory PeakFlat.ActualFourierLaw
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

theorem paired_card {X : Type*} (s : Finset X) (f : X → X) (hf : Function.Involutive f)
    (h : ∀ x ∈ s, f x ∈ s ∧ f x ≠ x) : Even s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    obtain ⟨hy,hne⟩ := h x hx
    have hy' : f x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne,hy⟩
    let t := (s.erase x).erase (f x)
    have ht : t ⊂ s := (Finset.erase_ssubset hy').trans (Finset.erase_ssubset hx)
    have hm : Even t.card := by
      apply ih t ht
      intro a ha
      obtain ⟨ha₁,ha₂⟩ := Finset.mem_erase.mp ha
      obtain ⟨ha₃,ha₄⟩ := Finset.mem_erase.mp ha₂
      obtain ⟨hy₁,hy₂⟩ := h a ha₄
      have hb : f a ≠ x := fun e => ha₁ ((hf a).symm.trans (congrArg f e))
      exact ⟨Finset.mem_erase.mpr ⟨fun e => ha₃ (hf.injective e),
        Finset.mem_erase.mpr ⟨hb,hy₁⟩⟩,hy₂⟩
    rw [← Finset.card_erase_add_one hx,← Finset.card_erase_add_one hy',add_assoc]
    exact hm.add even_two

theorem fourier_conj [MeasurableSpace V] (ν : Measure V) (x : V) :
    fourier ν (-x)=(starRingEnd ℂ) (fourier ν x) := by
  unfold PeakFlat.ActualFourierLaw.fourier
  rw [smul_neg,charFun_neg]

namespace Presentation
variable [FiniteDimensional ℝ V] {T : PeakSystem I V} (P : Presentation T G)

theorem neg_mem (hc : ∀ x, T.F (-x) = (starRingEnd ℂ) (T.F x))
    {v : peakSpace T} (hv : P.Peak v) : P.Peak (-v) := by
  have h := P.universal_peak hv P.step_large
  apply P.peak_of_center (neg_ne_zero.mpr hv.1) P.step_large
  have he (g : G) : P.center g (-v)= -P.center g v := by rw [center,center,map_neg]; rfl
  unfold PeakSystem.Extremal
  simp only [he,norm_neg,hc,Complex.norm_conj]
  exact h

theorem slice_even (hc : ∀ x, T.F (-x) = (starRingEnd ℂ) (T.F x))
    {a : ℝ} (ha : 0 < a) : Even (P.slice a).ncard := by
  classical
  have hs := P.slice_finite ha
  rw [Set.ncard_eq_toFinset_card _ hs]
  apply paired_card _ (fun x => -x) neg_neg
  intro v hv
  obtain ⟨hp,hl,hu⟩ := hs.mem_toFinset.mp hv
  refine ⟨hs.mem_toFinset.mpr ⟨P.neg_mem hc hp,by simpa only [norm_neg] using And.intro hl hu⟩,?_⟩
  intro he
  have hz : (2:ℝ) • v=0 := by
    rw [two_smul]
    exact (congrArg (fun y => y+v) he).symm.trans (neg_add_cancel v)
  exact hp.1 ((smul_eq_zero.mp hz).resolve_left (by norm_num))

end Presentation
end PeakLink
