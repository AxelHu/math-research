import ConditionalPowers.AccumulateGrid

/-! Uniform grid input from exact dimensions and frame invariance.
For each prefix time we use compactness of probability measures on
the family of framed projections. No uniform rate of convergence of
the individual log-ball slopes is assumed. -/
noncomputable section
namespace ConditionalPowers.GridJump
open MeasureTheory Real Set Filter Topology
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct RealStopGeometry
  NormalizedWordOperator EntropyObservations MeasureLabelEntropy BlockGridGeometry
  DimensionSourceCap CompactFrameProducts
open scoped ENNReal

private theorem margin {X : Type*} [TopologicalSpace X] (g : X → ℝ)
    (h : LowerSemicontinuous g) {K : Set X} (hk : IsCompact K)
    {s : ℝ} (hs : ∀ P ∈ K, s < g P) :
    ∃ t a : ℝ, s < t ∧ t < a ∧ ∀ P ∈ K, a < g P := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨s+1,s+2,by linarith,by linarith,by simp [he]⟩
  obtain ⟨P,hP,hmin⟩ := (h.lowerSemicontinuousOn K).exists_isMinOn hne hk
  obtain ⟨t,hst,ht⟩ := exists_between (hs P hP)
  obtain ⟨a,hta,ha⟩ := exists_between ht
  exact ⟨t,a,hst,hta,fun _ hQ => ha.trans_le (hmin hQ)⟩

variable {I : Type*} [Fintype I] [DecidableEq I] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {T : I → Type*} [∀ i, NormedAddCommGroup (T i)] [∀ i, NormedSpace ℝ (T i)]
    [∀ i, FiniteDimensional ℝ (T i)]
    [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)] [∀ i, SecondCountableTopology (T i)]
    {J : Type*} [Fintype J] [DecidableEq J]

theorem uniform_input
    (p : ∀ i, Measure (A i)) [∀ i, IsProbabilityMeasure (p i)]
    (L : ∀ i, A i → T i →L[ℝ] T i) (b : ∀ i, A i → T i)
    (code : ∀ i, (ℕ → A i) → T i) (hm : ∀ i, Measurable (code i))
    (rec : ∀ i z, code i z = b i (z 0) + L i (z 0) (code i (fun j => z (j+1))))
    (d : ∀ i, A i → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i a, δ ≤ d i a)
    (pad : ∀ i, A i)
    (hL : ∀ i a x, ‖L i a x‖ = exp (-d i a) * ‖x‖)
    {R : ℝ} (hr : ∀ x, ‖eval code x‖ ≤ R)
    (dim : ((∀ i, T i) →L[ℝ] (J → ℝ)) → ℝ) (hl : LowerSemicontinuous dim)
    (hex : ∀ P : (∀ i, T i) →L[ℝ] (J → ℝ),
      FibreMeasure.exactLocal (((addressLaw p).map (eval code)).map P) (dim P))
    (hinv : ∀ P G, G ∈ closure (frames L d pad) → dim (P.comp G) = dim P) :
    UniformGridInput ((addressLaw p).map (eval code)) dim := by
  classical
  intro D hD s hs hstrict
  let C := closure (frames L d pad)
  let K := D ∪ compose D C
  have hk : IsCompact K :=
    hD.union (CompactFrameProducts.compact D C hD (NormalizedWordOperator.compact L d pad hL))
  obtain ⟨u,a,hsu,hua,hA⟩ := margin dim hl hD hstrict
  have ha : ∀ P ∈ K, a < dim P :=
    fun P hP => hP.elim (hA P) (test dim D C hA hinv P)
  let E := eval code
  let μ := addressLaw p
  have he : Measurable E := measurable_pi_lambda _ fun i => (hm i).comp (measurable_pi_apply i)
  obtain ⟨B,hB⟩ := hk.isBounded.exists_norm_le
  let R' := max 0 B * R
  have hb (P) (hP : P ∈ K) (x : Addr A) : ‖P (E x)‖ ≤ R' :=
    (P.le_opNorm _).trans (mul_le_mul ((hB P hP).trans (le_max_right ..))
      (hr x) (norm_nonneg _) (le_max_left ..))
  have hu := hs.trans hsu.le
  obtain ⟨M,hwin⟩ := ProjectionGrid.choice μ E he hr hb hk hu hua dim ha hex (error J R')
  refine ⟨u,u*M+error J R',0,hsu,?_⟩
  intro l hpos _
  refine ⟨cap R' l,fun P hp => ?_⟩
  have hframe : ∀ G ∈ C, P.comp G ∈ K :=
    fun G hg => Or.inr (CompactFrameProducts.mem hp hg)
  have hobs : Measurable (fun x => observe (cap R' l) (exp l • P x)) :=
    (observe_measurable _).comp (P.continuous.measurable.const_smul (exp l))
  rw [entropy_map_observation _ _ _ he hobs]
  exact accumulate p L b code hm rec d hδ hd pad (show P ∈ K from Or.inl hp) hframe
    hb hu (fun _ => hwin) l hpos.le

end ConditionalPowers.GridJump
