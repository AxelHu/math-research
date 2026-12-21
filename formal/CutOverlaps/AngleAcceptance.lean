import CutOverlaps.ScreenedDraw
import CutOverlaps.AngleMatch
import CutOverlaps.TestUnion

/-! Compatibility with a heavy child is tested only when the
common flag is off. Both events are measurable on the original
two-sided path. -/

noncomputable section
open Set MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Angles.Draw
open Components Grid Phase

variable {A I : Type*} [MeasurableSpace A] [Nonempty A] [Fintype I] {b m l k : ℕ}
    {p : Process A} {c : ℕ → ℤ} {S : Set (Path A)} {β : ℝ}
    (s : Draw p c k S m l β) (d : Coding A I) (θ : ℝ) (M : ℕ)
    (u : Word A b) (H : Word A m) (e : Children p l β)

def accept := matchSet d θ M u H e.inputs \ s.flag b

theorem accept_later : later 0 (s.accept d θ M u H e) := by
  intro x y same
  exact and_congr (match_later x y same) (not_congr (s.after b x y same))

theorem accept_pull (v : Word A b) :
    frame v H ⁻¹' s.accept d θ M u H e =
      frame v H ⁻¹' matchSet d θ M u H e.inputs \ s.screen.mark := by
  rw [accept,preimage_diff,s.pulls]

theorem honest :
    Covered p.law (frame (l := l) u H ⁻¹' matchSet d θ M u H e.inputs) β :=
  fun G => ⟨e.fine G,e.coarse G,e.t,e.positive,e.bound G,fun y hy => match_self G y hy⟩

def ListedCells (v : Word A b) (ε : ℝ) : Prop :=
  ∀ (y : Path A) (g : Word A l), ∃ t : Finset (Set (Word A l)),
    t.card * tolerance s.screen.t ≤ ε ∧
    ∀ G ∈ s.screen.label.atPoint g, ∀ z ∈ e.inputs G,
      frame u H (G,z) ∈ (d.cell θ M).atPoint (frame v H (G,y)) →
        (s.screen.angle y).atPoint G ∈ t

theorem listed {v : Word A b} {ε : ℝ} (h : s.ListedCells d θ M u H e v ε) :
    s.screen.compatible (frame v H ⁻¹' matchSet d θ M u H e.inputs) ε := by
  intro y g
  obtain ⟨t,cost,all⟩ := h y g
  refine ⟨t,cost,?_⟩
  intro G label yes
  obtain ⟨z,hz,eq⟩ := (match_frame (H := H) (d := d) (θ := θ) (M := M)
    (u := u) (D := e.inputs) v G y).mp yes
  exact all G label z hz eq

variable [Fintype A] [MeasurableSingletonClass A]

theorem accept_measurable : MeasurableSet (s.accept d θ M u H e) :=
  match_measurable.diff (s.flag_measurable _)

theorem accept_visible :
    ((observed d θ b m l M).pair (Cells.flag (s.flag b) (s.flag_measurable b))).refines
      (Cells.flag (s.accept d θ M u H e) (s.accept_measurable d θ M u H e)) := by
  apply (Decision.flag_iff _).mpr
  intro x y same
  have a := (Decision.flag_iff _).mp
    (Cells.snd (observed d θ b m l M) (Cells.flag (s.flag b) (s.flag_measurable b))) x y same
  exact and_congr (match_visible same.1).symm (not_congr a)

end CutOverlaps.Angles.Draw
