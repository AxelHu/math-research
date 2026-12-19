import PeakCoeff.Link.CentralReturn

/-! Arithmetic form used for translating an optimizer. Work with
the actual difference (I - A^L)b in the projected space; the sign and
the shift by L in the auxiliary real lag are both explicit. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology PeakFlat.DiscreteClockWords
  PeakFlat.PeriodicEdgesFromTraces PeakFlat.ClockFrequencyOrbit
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : PeakSystem I V}
  (P : Presentation T G) [Fintype (K P.C.time)]

def difference (i₀ : I) (x : peakSpace T) : peakSpace T :=
  x-P.S.rep (P.step^(period P.duration P.rot i₀)) x

omit [Fintype (K P.C.time)] in
theorem freq_at (v : peakSpace T) (k : K P.C.time) (n : ℤ) :
    P.act k.val (P.freq v n P.initial)=P.freq v n k := by
  change P.act k.val (P.act (P.step^(-n)*1) v)=P.act (P.step^(-n)*k.val) v
  rw [mul_one,P.act_mul]

theorem difference_lag (v : peakSpace T) (i₀ : I) (b : I → peakSpace T)
    (k : K P.C.time) (i : I) (n : ℕ) :
    let L := period P.duration P.rot i₀
    inner ℝ (P.S.rep k.val (P.difference i₀ (b i))) (P.freq v ((n:ℤ)+L) P.initial) =
      -phaseLag (P.freq v) b L k i n := by
  dsimp only
  rw [← ContinuousLinearMap.adjoint_inner_right,← act,P.freq_at,difference,inner_sub_left,
    ← ContinuousLinearMap.adjoint_inner_right,← act,P.freq_return,phaseLag,neg_sub]

theorem offset_estimate {v : peakSpace T} (hv : P.Peak v)
    {i₀ : I} {b : I → peakSpace T} (hb : Offsets b i₀)
    (k : K P.C.time) (i : I) :
    ∃ q C : ℝ, 0<q ∧ q<1 ∧ 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∃ a : ℤ,
      |inner ℝ (P.S.rep k.val (P.difference i₀ (b i))) (P.freq v n P.initial) - (a:ℝ)| ≤ C*q^n := by
  let L := period P.duration P.rot i₀
  let f := phaseLag (P.freq v) b L k i
  obtain ⟨q,C,hq,hq₁,hC,h⟩ := P.lag_geometric hv hb k i
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨q,C/q^L,hq,hq₁,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+L)] with n hn
  let m := n-L
  have hm : N≤m := by unfold m; omega
  have he : n=m+L := by unfold m; omega
  refine ⟨-round (f m),?_⟩
  have hl : inner ℝ (P.S.rep k.val (P.difference i₀ (b i))) (P.freq v n P.initial) = -f m := by
    have hu := P.difference_lag v i₀ b k i m
    rw [show (n:ℤ)=(m:ℤ)+L by exact_mod_cast he]
    exact hu
  have hp : C/q^L*q^n=C*q^m := by
    rw [he,pow_add]
    field_simp
  rw [hl,Int.cast_neg,neg_sub_neg,abs_sub_comm,hp]
  exact hN m hm

end PeakLink.Presentation
