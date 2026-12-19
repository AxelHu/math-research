import ResonantClocks.JointSlope
import ResonantClocks.UniformSublevels

/-! A compact analytic family need not lie in a finite-dimensional
space of functions on the source. Allow nonlinear parameters and
different continuation domains for the slices. -/
noncomputable section
namespace ResonantClocks.Joint
open MeasureTheory Filter Topology Real Sublevel
open SimilarityDimension ResonantClocks.CodedEscape
open MultiplicativeConvolutions.UniformAnalyticJet

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {f : P × (∀ i, E i) → ℝ}

/-- A compact set with arbitrary fibres. At each point the connected
source patch may depend on both that point and its parameter. Only the
source slice has to be continued along the patch. -/
theorem compact (hf : ∀ i, (D i).Full) {K : Set (P × (∀ i, E i))}
    (hk : IsCompact K) (ha : AnalyticOnNhd ℝ f K)
    (hn : ∀ z ∈ K, ∃ Ω, IsPreconnected Ω ∧ z.2 ∈ Ω ∧
      AnalyticOnNhd ℝ (slice f z.1) Ω ∧ ∃ y ∈ Ω, f (z.1,y) ≠ 0) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p : P, ∀ u : ℝ, 0 < u →
      (law D).real {x | (p,x) ∈ V ∧ |f (p,x)| ≤ u} ≤ C*u^c := by
  classical
  have h : ∃ V, IsOpen V ∧ K ⊆ V ∧ Decays (law D) f V := by
    apply compact_decay hk
    rintro ⟨p,x⟩ hpx
    obtain ⟨Ω,hΩ,hx,hs,hny⟩ := hn (p,x) hpx
    obtain ⟨n,hjet⟩ := some_nonzero_jet hΩ hs hx hny
    have hv : ∃ m, iteratedFDeriv ℝ n (slice f p) x m ≠ 0 := by
      by_contra! he
      exact (norm_pos_iff.mp hjet) (ContinuousMultilinearMap.ext he)
    obtain ⟨m,hm⟩ := hv
    exact jet D hf (ha _ hpx) m hm
  obtain ⟨V,ho,hV,c,hc,h⟩ := h
  obtain ⟨C,hC,hp⟩ := power_of_exponential (law D)
    (fun p u => {x | (p,x) ∈ V ∧ ‖f (p,x)‖ ≤ u}) hc h
  exact ⟨V,ho,hV,C,c,hC,hc,by simpa only [Real.norm_eq_abs] using hp⟩

/-- Uniform on two open neighbourhoods. Nontriviality only needs
to be tested on the initial compact set of parameters. -/
theorem nearby (hf : ∀ i, (D i).Full) {T : Set P} {Ω K : Set (∀ i, E i)}
    (hT : IsCompact T) (hK : IsCompact K) (hΩ : IsPreconnected Ω) (hk : K ⊆ Ω)
    (ha : AnalyticOnNhd ℝ f (T ×ˢ Ω)) (hn : ∀ p ∈ T, ∃ y ∈ Ω, f (p,y) ≠ 0) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ T ⊆ U ∧ K ⊆ V ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p ∈ U, ∀ u : ℝ, 0 < u →
      (law D).real {x ∈ V | |f (p,x)| ≤ u} ≤ C*u^c := by
  have hK' : AnalyticOnNhd ℝ f (T ×ˢ K) :=
    fun z hz => ha z ⟨hz.1,hk hz.2⟩
  obtain ⟨W,ho,hw,C,c,hC,hc,h⟩ := compact D hf (hT.prod hK) hK'
    (fun z hz => ⟨Ω,hΩ,hk hz.2,
      fun y hy => analytic_slice (ha (z.1,y) ⟨hz.1,hy⟩),hn z.1 hz.1⟩)
  obtain ⟨U,V,hU,hV,hu,hv,hs⟩ := generalized_tube_lemma hT hK ho hw
  refine ⟨U,V,hU,hV,hu,hv,C,c,hC,hc,fun p hp u hu => ?_⟩
  apply le_trans _ (h p u hu)
  exact measureReal_mono fun _ hx => ⟨hs ⟨hp,hx.1⟩,hx.2⟩

theorem product (hf : ∀ i, (D i).Full) {T : Set P} {Ω K : Set (∀ i, E i)}
    (hT : IsCompact T) (hK : IsCompact K) (hΩ : IsPreconnected Ω) (hk : K ⊆ Ω)
    (ha : AnalyticOnNhd ℝ f (T ×ˢ Ω)) (hn : ∀ p ∈ T, ∃ y ∈ Ω, f (p,y) ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ p ∈ T, ∀ u : ℝ, 0 < u →
      (law D).real {x ∈ K | |f (p,x)| ≤ u} ≤ C*u^c := by
  obtain ⟨U,V,_,_,hu,hv,C,c,hC,hc,h⟩ := nearby D hf hT hK hΩ hk ha hn
  refine ⟨C,c,hC,hc,fun p hp u hu' => ?_⟩
  apply le_trans _ (h p (hu hp) u hu')
  exact measureReal_mono fun _ hx => ⟨hv hx.1,hx.2⟩

end ResonantClocks.Joint
