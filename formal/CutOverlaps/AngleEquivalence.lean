import CutOverlaps.ReadExperiment

/-! The finite-word hypothesis is equivalent both to the full
path formulation and to a single path experiment at the origin. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Phase Angles

variable {𝕜 A K : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Fintype K]
    {g : A → 𝕜 → 𝕜} {I J : Set 𝕜} {r : RegularSystem g I J}
    {s : Presentation r.inner K} {f : Angles.Readout 𝕜 K} {p : Process A}
    {L k T : ℕ} {ε κ : ℝ}

def AngularDraw.at_origin (q : AngularDraw p s f ε κ T k 0 L) :
    WordExperiment p s f ε κ T k L where
  l := q.l
  width := q.width
  pos := positionsOf q.cuts k
  retained := block 0 q.l '' q.event
  mass := by
    rw [←whole_reading p q.l q.first,measureReal_def,Measure.map_apply (measurable_block _ _)
      (Set.toFinite _).measurableSet,show block 0 q.l ⁻¹' (block 0 q.l '' q.event) = q.event from
        screen_project q.screened]
    exact q.mass
  label := q.label
  together := fun y u _ v _ same => q.tight y u v same
  entropy := by
    intro y
    rw [←whole_reading p q.l q.first,last_piece p q.last,←read_conditioned p q.screened]
    exact q.entropy y

def AtOrigin (p : Process A) (s : Presentation r.inner K) (f : Angles.Readout 𝕜 K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ κ : ℝ, 0 < κ ∧ ∃ T k : ℕ,
    ∀ᶠ L : ℕ in atTop, Nonempty (AngularDraw p s f ε κ T k 0 L)

theorem AtOrigin.finite (h : AtOrigin p s f) :
    FiniteAngles p s f := by
  intro ε pos
  obtain ⟨κ,hκ,T,k,a⟩ := h ε pos
  refine ⟨κ,hκ,T,k,?_⟩
  filter_upwards [a] with L avail
  obtain ⟨q⟩ := avail
  exact ⟨q.at_origin⟩

theorem AngularInput.origin (h : AngularInput p s f) :
    AtOrigin p s f := by
  intro ε pos
  obtain ⟨κ,hκ,T,k,a⟩ := h ε pos
  refine ⟨κ,hκ,T,k,?_⟩
  exact a.mono fun _ avail => avail 0

theorem angular_iff_words :
    AngularInput p s f ↔ FiniteAngles p s f :=
  ⟨fun h => h.origin.finite,FiniteAngles.angular⟩

theorem angular_iff_origin :
    AngularInput p s f ↔ AtOrigin p s f :=
  ⟨AngularInput.origin,fun h => h.finite.angular⟩

end CutOverlaps.Geometric
