import CutOverlaps.PullTests
import CutOverlaps.SlotTests

/-! Pull the two-sided tests on grouped words back to the
original process. The centering shift puts the first tested
word at position n * ℓ within an odd multiple of ℓ symbols. -/

noncomputable section
open MeasureTheory Filter Set MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

variable {A : Type*}

def rawLength (ℓ n : ℕ) := (2*n+1)*ℓ

def centerMap (ℓ n : ℕ) : Path A → Path (Word A ℓ) :=
  shift n ∘ groupWords ℓ

def chosen (ℓ n : ℕ) (x : Path A) := centerMap ℓ n x 0

def surroundings (ℓ n : ℕ) : Path A → (↥(positions n) → Word A ℓ) :=
  neighbors n ∘ centerMap ℓ n

theorem chosen_block (ℓ n : ℕ) (x : Path A) :
    chosen ℓ n x = block (n*ℓ) ℓ x := by
  funext i
  simp [chosen,centerMap,groupWords,shift,block]

theorem semiconj (ℓ n : ℕ) :
    Function.Semiconj (centerMap (A := A) ℓ n)
      (shift (rawLength ℓ n)) (shift (stride n)) := by
  intro x
  funext j i
  simp only [centerMap,groupWords,Function.comp_apply,shift,rawLength,stride]
  push_cast
  congr 1
  ring

variable [MeasurableSpace A]

theorem center_preserving (p : Process A) (ℓ n : ℕ) :
    MeasurePreserving (centerMap ℓ n) p.law (p.blocked ℓ).law := by
  have cut : MeasurePreserving (groupWords ℓ) p.law (p.blocked ℓ).law :=
    ⟨group_measurable _,rfl⟩
  have move : MeasurePreserving (shift n) (p.blocked ℓ).law (p.blocked ℓ).law :=
    ⟨measurable_shift _,(p.blocked ℓ).stationary _⟩
  exact move.comp cut

variable [MeasurableSingletonClass A] [Fintype A] [DecidableEq A]

theorem for_raw (p : Process A) (hp : p.Positive) (ℓ : ℕ)
    {q : Word A ℓ → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ < ε ∧
        AllTests p.law (shift (rawLength ℓ n)) (chosen ℓ n) (surroundings ℓ n) G q r ρ := by
  obtain ⟨ρ,hρ,hs⟩ := for_blocks p hp ℓ pos qs he nr sr
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [hs] with n h
  obtain ⟨G,mG,small,good⟩ := h
  have hf := center_preserving p ℓ n
  refine ⟨centerMap ℓ n ⁻¹' G,hf.measurable mG,?_,good.pullback hf (semiconj ℓ n)⟩
  rw [←preimage_compl,measureReal_def,←Measure.map_apply hf.measurable mG.compl,hf.map_eq]
  exact small

end CutOverlaps.Slots
