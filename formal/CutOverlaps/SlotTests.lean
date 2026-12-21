import CutOverlaps.Slots

/-!
# From one-sided absolute continuity to all the resampling tests

A test law may be any strictly positive probability vector.
For a word slot use the process of grouped spellings.
-/

noncomputable section
open MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [DecidableEq A]

theorem from_positive {μ : Measure (Path A)} [IsProbabilityMeasure μ]
    (inv : ∀ b, μ.map (shift b) = μ)
    (positive : ∀ᵐ x ∂μ, ∀ a, 0 < μ[letter (fun z => z 0) a | exteriorSigma A 0 1] x)
    {q : A → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path A), MeasurableSet G ∧ μ.real Gᶜ < ε ∧
        AllTests μ (shift (stride n)) (fun z => z 0) (neighbors n) G q r c :=
  finite_energy_resampling (T := fun n => shift (stride n))
    (V := fun n => neighbors n) (m := history A)
    (fun _ => ⟨measurable_shift _,inv _⟩) progression increasing exhausted positive
    pos qs he nr sr

theorem from_cut (p : Process A) (hp : p.Positive)
    {q : A → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ < ε ∧
        AllTests p.law (shift (stride n)) (fun z => z 0) (neighbors n) G q r c := by
  refine from_positive p.stationary ?_ pos qs he nr sr
  filter_upwards [p.finite_energy hp] with x h
  intro a
  have eq : occurrence 0 (fun _ : Fin 1 => a) = {z : Path A | z 0 = a} := by
    ext y
    simp [occurrence]
  have positive := h 0 1 (fun _ => a)
  rw [Process.posterior,eq] at positive
  exact positive

theorem for_blocks (p : Process A) (hp : p.Positive) (k : ℕ)
    {q : Word A k → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path (Word A k)), MeasurableSet G ∧ (p.blocked k).law.real Gᶜ < ε ∧
        AllTests (p.blocked k).law (shift (stride n)) (fun z => z 0) (neighbors n) G q r c :=
  from_cut (p.blocked k) (p.positive_blocks hp k) pos qs he nr sr

end CutOverlaps.Slots
