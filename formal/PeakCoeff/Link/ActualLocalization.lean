import PeakCoeff.Link.PeakGeometry
import PeakCoeff.Link.OffsetEstimate
import PeakCoeff.Link.GaugeSigns

/-! From the original self-similar probability to the geometric,
arithmetic and Fourier localization estimates. All rates in this
file are consequences. No discreteness, spectral profile or clock
hypothesis is present in the entry theorem. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology MeasureTheory PeakFlat.DiscreteClockWords
  PeakFlat.ActualFourierLaw PeakFlat.ActualMeshRate PeakFlat.LowPassSchwartz
  PeakFlat.RenewalWordSummability
open scoped ENNReal NNReal
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {T : PeakSystem I V}

structure Profiles (P : Presentation T G) [Fintype (K P.C.time)]
    (ν : Measure V) (A : I → V →L[ℝ] V) (b : I → V) (i₀ : I) : Prop where
  period_pos : 0 < period P.duration P.rot i₀
  central : ∀ g, Commute (P.step^(period P.duration P.rot i₀)) g
  power : P.gen i₀^(orderOf (P.rot i₀)) = P.step^(period P.duration P.rot i₀)
  waves : ∀ v, P.Peak v →
    ∃ H : Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀,
      (∀ (w : List I) (n : ℕ) (k : K P.C.time), wordDuration P.duration w ≤ n →
        let m := n-wordDuration P.duration w
        ‖fourier (prefixLaw ν A b w) (P.freq v n k:V)-(T.θ:ℂ)*H.u n k‖ ≤
          H.M*H.σ^(m/H.D)+T.θ*H.B*H.q^m) ∧
      (∃ B : ℝ, 0≤B ∧ ∀ m n : ℕ, m ≤ n → ∀ (k : K P.C.time) (z : V),
        ‖fourier ν ((P.freq v n k:V)+z)-(T.θ:ℂ)*H.u n k*fourier ν z‖ ≤
          B*P.S.scale P.step^(n-m)*‖z‖ + H.M*H.σ^(m/H.D) + T.θ*H.B*H.q^m)
  arithmetic : ∀ v, P.Peak v → ∀ (k : K P.C.time) (i : I),
    ∃ q C : ℝ, 0<q ∧ q<1 ∧ 0≤C ∧ ∀ᶠ n : ℕ in atTop, ∃ a : ℤ,
      |inner ℝ (P.S.rep k.val (P.difference i₀ ((peakSpace T).orthogonalProjection (b i))))
        (P.freq v n P.initial) - (a:ℝ)| ≤ C*q^n
  signs : ∀ v, P.Peak v → P.Peak (-v)
  conjugate : ∀ v (H : Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀)
    (H' : Gauge P.duration P.rot (P.value (-v)) (P.edge (-v)) T.θ i₀) n k,
    H'.u n k=(starRingEnd ℂ) (H.u n k)

theorem profiles (P : Presentation T G) [Fintype (K P.C.time)]
    (ν : Measure V) [IsProbabilityMeasure ν] (A : I → V →L[ℝ] V) (b : I → V)
    (i₀ : I) (hb : b i₀=0)
    (hF : T.F=fourier ν) (hA : ∀ i,T.L i=(A i).adjoint)
    (hc : ∀ i x, T.c i x=phase x (b i)) : Profiles P ν A b i₀ := by
  have ht := actual_offsets T b i₀ hb hc
  have hneg : ∀ x, T.F (-x)=(starRingEnd ℂ) (T.F x) := by rw [hF]; exact fourier_conj ν
  refine ⟨period_pos _ _ _ (P.duration_pos i₀),P.central i₀,P.return_power i₀,?_,
    fun _ hv => P.offset_estimate hv ht,fun _ hv => P.neg_mem hneg hv,
    fun _ H H' => P.gauge_conj hneg H H'⟩
  intro v hv
  obtain ⟨H⟩ := P.gauge hv ht
  refine ⟨H,P.prefix_bound ν A b hF hA hc H,?_⟩
  simpa only [Presentation.profileError,hF] using P.uniform_shift H

variable [Nontrivial V]

theorem actual_localization (ν : Measure V) [IsProbabilityMeasure ν]
    (U : I → V ≃ₗᵢ[ℝ] V) (b : I → V) (p r : I → ℝ)
    (hp : ∀ i, 0<p i) (hm : ∑ i, p i=1) (hr : ∀ i, 0<r i ∧ r i<1)
    (hν : ν=∑ i, ENNReal.ofReal (p i) • ν.map (fun x => r i • U i x+b i))
    (hSpan : affineSpan ℝ ν.support=⊤) (hθ : 0<peakHeight ν) (i₀ : I) (hb : b i₀=0) :
    let A := fun i => r i • (U i).toContinuousLinearEquiv.toContinuousLinearMap
    ∃ T : PeakSystem I V, T.F=fourier ν ∧ T.θ=peakHeight ν ∧ T.p=p ∧ T.r=r ∧
      (∀ i, T.L i=(A i).adjoint) ∧ (∀ i x, T.c i x=phase x (b i)) ∧
      ∃ H : Subgroup (peakSpace T →L[ℝ] peakSpace T)ˣ,
        ∃ (P : Presentation T H) (S : (V →L[ℝ] V)ˣ),
        letI := P.stateFin
        Geometry P S ∧ Profiles P ν A b i₀ := by
  obtain ⟨T,hF,hθ',hp',hr',hL,hc,x,hx⟩ := actual_peak_system ν U b p r hp hm hr hν hSpan hθ
  obtain ⟨H,⟨P⟩⟩ := exists_presentation T hx
  obtain ⟨S,hS⟩ := P.geometry hx (by rw [hF]; exact fourier_conj ν)
  letI := P.stateFin
  exact ⟨T,hF,hθ',hp',hr',hL,hc,H,P,S,hS,profiles P ν _ b i₀ hb hF hL hc⟩

end PeakLink
