import CutOverlaps.WordScreen
import CutOverlaps.IgnoredWords

/-! A finite angular experiment. At each scale one takes a
bounded number of independent ordinary word draws and retains
a fixed positive mass. Only pairs of retained words need satisfy
the localization estimate. All objects are finite. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Angles TestGeometry

variable {𝕜 A K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {p : Process A}
    {l L k T : ℕ} {ε κ : ℝ}

def Together (s : Presentation r.inner K) (label : Cells (Word A l)) (E : Set (Word A l))
    (L : ℕ) : Prop :=
  ∀ y G₀, G₀ ∈ E → ∀ G ∈ E, G ∈ label.atPoint G₀ →
    dist (product g G (s.point y)) (product g G₀ (s.point y)) ≤ period L

omit [MeasurableSpace 𝕜] [Fintype K] in
theorem Together.tight {label : Cells (Word A l)} {E : Set (Word A l)}
    (within : Together s label E L) : Tight s (label.isolate E) L := by
  classical
  intro y G₀ G hg
  by_cases h : G₀ ∈ E
  · change G ∈ (if G₀ ∈ E then label.atPoint G₀ ∩ E else {G₀}) at hg
    rw [if_pos h] at hg
    exact within _ _ h _ hg.2 hg.1
  · change G ∈ (if G₀ ∈ E then label.atPoint G₀ ∩ E else {G₀}) at hg
    rw [if_neg h] at hg
    rw [show G = G₀ from hg,dist_self]
    exact (period_pos _).le

structure WordExperiment (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K)
    (ε κ : ℝ) (T k L : ℕ) where
  l : ℕ
  width : l ≤ T*L
  pos : Fin k → ℕ
  retained : Set (Word A l)
  mass : κ ≤ (onWords p l pos).real retained
  label : Cells (Word A l)
  together : Together s label retained L
  entropy : ∀ y, ((Fintype.card K:ℝ)-ε)*L ≤
    Cells.entropy (ProbabilityTheory.cond (onWords p l pos) retained) univ (f.cells s L y) label

def FiniteAngles (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ T k : ℕ,
    ∀ᶠ L : ℕ in atTop, Nonempty (WordExperiment p s f ε κ T k L)

def WordExperiment.at_prefix (e : WordExperiment p s f ε κ T k L) (positive : 0 < κ)
    (m : ℕ) : AngularDraw p s f ε κ T (k+1) m L where
  cuts := locations m (endAt e.l e.pos)
  event := screen m e.retained
  measurable := screen_measurable _ _
  mass := e.mass.trans_eq (screen_mass p m e.pos e.retained).symm
  l := e.l
  width := e.width
  first := locations_first m _ k
  last := by rw [locations,ends_here]
  screened := screen_reads m e.retained
  label := e.label.isolate e.retained
  tight := e.together.tight
  entropy := by
    intro y
    haveI : IsProbabilityMeasure (onWords p e.l e.pos) := pieces_probability p _ _ _
    rw [screen_law,Cells.accepted_entropy _ _ _ (positive.trans_le e.mass)]
    exact e.entropy y

theorem FiniteAngles.angular (h : FiniteAngles p s f) :
    AngularInput p s f := by
  intro ε pos
  obtain ⟨κ,positive,T,k,a⟩ := h ε pos
  refine ⟨κ,positive,T,k+1,?_⟩
  filter_upwards [a] with L avail
  intro m
  obtain ⟨e⟩ := avail
  exact ⟨e.at_prefix positive m⟩

end CutOverlaps.Geometric
