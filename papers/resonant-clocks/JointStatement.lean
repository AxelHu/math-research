import ResonantClocks.JointSublevels

/-! A parameter may move uniformly over a compact set of auxiliary
directions. The test of nonvanishing is made only at the base point. -/
open MeasureTheory SimilarityDimension ResonantClocks Filter Topology
noncomputable section

namespace ResonantClocks.Statements

variable {I : Type*} [Fintype I]
    {A E : I → Type*} [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (D : ∀ i, SIFS (A i) (E i))
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]

theorem moving_parameters (hf : ∀ i, (D i).Full) {T : Set Q}
    {Ω K : Set (∀ i, E i)} (p : P) (hT : IsCompact T) (hK : IsCompact K)
    (ho : IsConnected Ω) (hk : K ⊆ Ω)
    (g : (P × Q) × (∀ i, E i) → ℝ)
    (ha : ∀ J ∈ T, ∀ x ∈ Ω, AnalyticAt ℝ g ((p,J),x))
    (hn : ∀ J ∈ T, ∃ y ∈ Ω, g ((p,J),y) ≠ 0) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ a in 𝓝 p, ∀ J ∈ T, ∀ u : ℝ, 0 < u →
      (Measure.pi fun i => (D i).measure).real
        {x ∈ K | |g ((a,J),x)| ≤ u} ≤ C*u^c := by
  have han : AnalyticOnNhd ℝ g (({p} ×ˢ T) ×ˢ Ω) := by
    rintro ⟨⟨a,J⟩,x⟩ ⟨⟨ha',hj⟩,hx⟩
    change a = p at ha'
    subst a
    exact ha J hj x hx
  have hnz : ∀ z ∈ ({p} ×ˢ T), ∃ y ∈ Ω, g (z,y) ≠ 0 := by
    rintro ⟨a,J⟩ ⟨ha',hj⟩
    change a = p at ha'
    subst a
    exact hn J hj
  obtain ⟨U,V,hU,_,h₁,h₂,C,c,hC,hc,h⟩ :=
    Joint.nearby D hf (isCompact_singleton.prod hT) hK ho.isPreconnected hk han hnz
  obtain ⟨W,G,hW,_,hp,hg,hs⟩ := generalized_tube_lemma isCompact_singleton hT hU h₁
  refine ⟨C,c,hC,hc,?_⟩
  filter_upwards [hW.mem_nhds (hp (Set.mem_singleton p))] with a haw
  intro J hj u hu
  apply le_trans _ (h (a,J) (hs ⟨haw,hg hj⟩) u hu)
  exact measureReal_mono fun _ hx => ⟨h₂ hx.1,hx.2⟩

#print axioms moving_parameters
#print axioms ResonantClocks.Joint.compact
end ResonantClocks.Statements
