import CutOverlaps.CodingAccuracy
import CutOverlaps.PhaseDecay

/-! Uniform recovery on the actual process. A fixed phase
simultaneously handles both grids and all relevant indices. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Coding
open Grid

variable {A I : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] {p : Process A} {g : Coding A I}
    {θ C : ℝ} {D N i : ℕ}

def recovery (d : g.Distortion D) (good : g.Good p.law θ)
    (big : 6 ≤ N) (large : 2*Fintype.card I ≤ C)
    (gap₁ : (2:ℝ)^(D*(i+1)) * period (mid N) ≤ radius (low N))
    (gap₂ : (2:ℝ)^(D*(i+1)) * period (highLevel N) ≤ radius (fine N)) :
    Recovery (g.scales θ) p N i (count I) C := by
  have a := input_accuracy (θ := θ) d gap₁
  have b := output_accuracy (θ := θ) d gap₂
  refine {
    input := shift i ⁻¹' edge g.value (low N) θ (radius (low N))
    output := shift ((0:ℕ):ℤ) ⁻¹' edge g.value (fine N) θ (radius (fine N))
    small := (good.both i big).trans (div_le_div_of_nonneg_right large (by positivity))
    inputList := g.safe_lists θ a
    outputList := ?_
    backward := g.safe_read θ a
    forward := ?_ }
  · have h := g.safe_lists θ b
    rw [moved_zero] at h
    exact h
  have h := g.safe_read θ b
  rw [moved_zero] at h
  exact h

theorem all_recoveries (d : g.Distortion D) (good : g.Good p.law θ)
    (large : 2*Fintype.card I ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, (i:ℝ) ≤ C*N →
      Nonempty (Recovery (g.scales θ) p N i (count I) C) := by
  filter_upwards [eventually_ge_atTop 6,gaps C D] with N big gap
  intro i len
  exact ⟨recovery d good big large (gap i len).1 (gap i len).2⟩

theorem fixed_recoveries (p : Process A) (d : g.Distortion D) :
    ∃ θ : ℝ, ∀ C : ℝ, 2*Fintype.card I ≤ C →
      ∀ᶠ N : ℕ in atTop, ∀ i : ℕ, (i:ℝ) ≤ C*N →
        Nonempty (Recovery (g.scales θ) p N i (count I) C) := by
  obtain ⟨θ,good⟩ := g.phase p.law
  exact ⟨θ,fun _ large => all_recoveries d good large⟩

end CutOverlaps.Phase.Coding
