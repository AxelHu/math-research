import HolomorphicOverlaps.PlaneEstimate

/-!
# Absolute-precision returns on the physical domain

Both displacement tests use the entire closure of the original open set.
The input consists of initial systems and finite probabilistic trials,
with no auxiliary coding of the states or entropy inequalities required.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Metric Filter Topology History

variable {ι : Type*} {Ω V O Δ K : Set ℂ} {φ : ι → ℂ → ℂ}
  {f : List ι} {o : ℂ} {p q : ℕ → List ι}

theorem History.Suppression.widen (h : Suppression Ω Δ φ)
    (hs : Δ ⊆ O) : Suppression Ω O φ := by
  filter_upwards [h] with m hm
  intro U hU hdec c α hα
  obtain ⟨B₀,hB₀,T₀,hT₀,δ,hδ,η,hη,rate,hc,law⟩ := hm U c α hα
  refine ⟨B₀,hB₀,T₀,hT₀,δ,hδ,η,hη,rate,hc,?_⟩
  intro I _ _ _ w₀ E n J a R s d B T hB hT hw ht clock trial hf
  refine law I w₀ E n J a R s d B T hB hT hw ht clock
    ⟨trial.start,trial.initial,?_,trial.marked,trial.positive,trial.step⟩ hf
  intro j hj i hi
  have hu := trial.state j hj i hi
  exact ⟨hu.analytic.mono hs, fun x hx => hu.near x (hs hx)⟩

variable [Finite ι]

lemma DomainSystem.suppression (h : DomainSystem Ω V φ) (ho : o ∈ Ω)
    (hO : IsOpen O) (hΩ : closure Ω ⊆ O)
    (law : ∀ J, IsCompact J → J ⊆ Ω → ReturnFamily Ω J φ) :
    Suppression Ω O φ := by
  obtain ⟨Δ,hΔ,hs⟩ := h.extend ho hO hΩ
  obtain ⟨r,hr,hb⟩ := nhds_basis_closedBall.mem_iff.mp (h.domain.mem_nhds ho)
  have hn : (interior (closedBall o r)).Nonempty :=
    ⟨o, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds o hr)⟩
  obtain ⟨g⟩ := monitor hΔ (isCompact_closedBall o r) hb hn
  exact (g.suppression (law _ (isCompact_closedBall o r) hb)).widen hs

theorem DomainSystem.suppression_of_failure (h : DomainSystem Ω V φ)
    (g : NonrealSystem Ω φ f o) (hK : IsCompact K) (hne : K.Nonempty)
    (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K) (hf : ¬ ExponentialLower φ K)
    (hO : IsOpen O) (hΩ : closure Ω ⊆ O) :
    Suppression Ω O φ :=
  h.suppression g.center hO hΩ fun _ => h.returns_of_failure g hK hne hk hv hf

theorem DomainSystem.suppression_of_gap (h : DomainSystem Ω V φ)
    (g : NonrealSystem Ω φ f o) (hK : IsCompact K) (hne : K.Nonempty)
    (hk : K ⊆ Ω) (hv : ∀ i, MapsTo (φ i) K K)
    (heq : ∀ j, (p j).length = (q j).length)
    (hlog : Tendsto (fun j => -Real.log (wordGap φ K (p j) (q j)) / (p j).length)
      atTop atTop)
    (hO : IsOpen O) (hΩ : closure Ω ⊆ O) :
    Suppression Ω O φ :=
  h.suppression g.center hO hΩ fun _ => h.returns_of_gap g hK hne hk hv heq hlog

end HolomorphicOverlaps
