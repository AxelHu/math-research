import CutOverlaps.Delay

/-! Every sequence of finite point readings leaves at least
the hidden rate of spelling information almost surely. No bound
on the number of atoms of the readings is imposed. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Information
open Cells Components Phase

variable {A X K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : A → Action X} (s : Presentation f K) (meas : Measurable s.point)
    (Z : ℕ → Cells X) (p : Process A)

theorem reading_sees (n i : ℕ) (late : Nat.sqrt n + 1 ≤ i) :
    (Grid.moved (reading s meas Z i) i).refines
      (given ((s.observed meas).read (Z n)) i) := by
  rw [moved_reading]
  intro x y h
  refine ⟨?_,h.1⟩
  change s.point y ∈ (Z n).atPoint (s.point x)
  have eq : multiply f i (extend (block 0 i x)) = multiply f i x :=
    multiply_depends f i (read_extend _)
  have word := after_word f Z i n (sqrt_delay late) (block 0 i x)
    (s.point (shift i x)) (s.point (shift i y)) h.2
  rw [eq,s.word] at word
  rw [←s.word i y,multiply_depends f i (show block 0 i y = block 0 i x from h.1)]
  exact word

theorem reading_price (i : ℕ) :
    hiddenRate p (s.observed meas) ≤ entropy p.law univ (words A 1) (reading s meas Z i) :=
  (ciInf_le (observed_below p (s.observed meas)) i).trans
    ((s.observed meas).cost_le p.law (words A 1) (Grid.past A i) (schedule f Z i))

theorem observed_lower {t : ℝ} (lt : t < hiddenRate p (s.observed meas)) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      n*t ≤ bill p ((s.observed meas).read (Z n)) n x :=
  fine_history p (D := reading s meas Z) (Z := fun n => (s.observed meas).read (Z n))
    (reading_inc s meas Z) (reading_grows s meas Z)
    (Eventually.of_forall fun n i _ => reading_sees s meas Z n i)
    sqrt_short (reading_price s meas Z p) lt

end CutOverlaps.Information
