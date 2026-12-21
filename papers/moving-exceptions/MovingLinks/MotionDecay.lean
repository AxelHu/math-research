import MovingExceptions.MotionDet
import ResonantClocks.JointSublevels

/-! Uniform sublevels for the analytic motion score on a product
of full self-similar measures. Only the central parameter needs to
pass the span test and its witnesses may depend on the subspace. -/
noncomputable section
namespace MovingLinks
open MeasureTheory Module Set Function MovingExceptions.Motion MovingExceptions.Strips
open ResonantClocks.Sublevel
open SimilarityDimension ResonantClocks.CodedEscape

variable {I : Type*} [Fintype I] {A Y : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, NormedAddCommGroup (Y i)]
    [∀ i, InnerProductSpace ℝ (Y i)] [∀ i, FiniteDimensional ℝ (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    (D : ∀ i, SIFS (A i) (Y i))
    {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [CompleteSpace X]
    {k : ℕ} {P : E × (∀ i, Y i) → X →L[ℝ] Target k}

theorem motion_decay (hf : ∀ i, (D i).Full) {a : E} {Ω K : Set (∀ i, Y i)}
    (hΩ : IsPreconnected Ω) (hK : IsCompact K) (hk : K ⊆ Ω)
    (ha : ∀ x ∈ Ω, AnalyticAt ℝ P (a,x)) (hr : ∀ x ∈ Ω, Surjective (P (a,x)))
    (m : ℕ) (hn : ∀ J : Submodule ℝ E, finrank ℝ J = m → ∃ y ∈ Ω, directions P (a,y) J = ⊤) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ a ∈ U ∧ K ⊆ V ∧
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ b ∈ U, ∀ u ∈ frames E m,
        Sublevel (law D) V (fun x => score P ((b,u),x)) C c := by
  let T := ({a} : Set E) ×ˢ frames E m
  have hT : IsCompact T := isCompact_singleton.prod (compact_frames m)
  have hsc : AnalyticOnNhd ℝ (score P (m:=m)) (T ×ˢ Ω) := by
    rintro ⟨⟨b,u⟩,x⟩ ⟨⟨rfl,hu⟩,hx⟩
    exact analytic_score (ha _ hx) (hr _ hx)
  have hm : ∀ p ∈ T, ∃ x ∈ Ω, score P (p,x) ≠ 0 := by
    rintro ⟨b,u⟩ ⟨rfl,hu⟩
    obtain ⟨x,hx,hs⟩ := hn _ (dim_frame hu)
    exact ⟨x,hx,(positive hs).ne'⟩
  obtain ⟨W,V,hW,hV,hw,hv,C,c,hC,hc,h⟩ :=
    ResonantClocks.Joint.nearby D hf hT hK hΩ hk hsc hm
  obtain ⟨U,F,hU,_,hu,hF,hUF⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=a)) (compact_frames (E:=E) m) hW hw
  refine ⟨U,V,hU,hV,hu (mem_singleton a),hv,C,c,hC,hc,?_⟩
  intro b hb u hframe r hr _
  apply le_trans _ (h (b,u) (hUF ⟨hb,hF hframe⟩) r hr)
  exact measureReal_mono fun x hx => ⟨hx.1, (abs_of_nonneg (nonneg_score P ((b,u),x))).trans_le hx.2⟩

#print axioms motion_decay
end MovingLinks
