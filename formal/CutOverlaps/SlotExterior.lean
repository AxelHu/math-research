import CutOverlaps.ExteriorSampling

/-!
# A test may read both infinite sides of a finite list of holes

The holes start at zero and end at j times the stride. The exterior
records every other coordinate, including later sites on the same
progression. A conditioning event can consequently specify arbitrary
measurable information from those sites.
-/

noncomputable section
open MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Slots

def away (n j : ℕ) (b : ℤ) := ∀ i : ℕ, i ≤ j → b ≠ i * stride n

abbrev outer (A : Type*) (n j : ℕ) : MeasurableSpace (Path A) :=
  ⨆ b : ℤ, ⨆ _ : away n j b, site A b

variable {A : Type*}

lemma outside_site {n j : ℕ} {b : ℤ} (hb : away n j b) : site A b ≤ outer A n j :=
  le_iSup_of_le b (le_iSup_of_le hb le_rfl)

lemma outside_advance (n j : ℕ) :
    outer A n (j+1) ≤ MeasurableSpace.comap (shift (stride n)) (outer A n j) := by
  refine iSup_le fun b => iSup_le fun h => translated (outside_site ?_)
  intro i small eq
  apply h (i+1) (Nat.succ_le_succ small)
  push_cast
  linarith

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

lemma finite_horizons (n : ℕ) :
    Horizons (history A n) (exteriorSigma A 0 1) inferInstance
      (shift (stride n)) (fun x => x 0) (neighbors n) (outer A n) := by
  refine ⟨progression n,?_,?_,?_,outside_advance n⟩
  · intro j
    exact iSup_le fun b => iSup_le fun h => outside_site (fun i _ => h i)
  · intro j
    refine iSup_le fun b => iSup_le fun hb => site_exterior ?_
    simpa only [Nat.cast_zero,zero_mul] using hb 0 (Nat.zero_le j)
  · intro i j h
    exact iSup_le fun b => iSup_le fun hb =>
      outside_site (fun k hk => hb k (hk.trans h))

variable [DecidableEq A]

theorem outside_positive {μ : Measure (Path A)} [IsProbabilityMeasure μ]
    (inv : ∀ b, μ.map (shift b) = μ)
    (positive : ∀ᵐ x ∂μ, ∀ a, 0 < μ[letter (fun z => z 0) a | exteriorSigma A 0 1] x)
    {q : A → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path A), MeasurableSet G ∧ μ.real Gᶜ < ε ∧
        OutsideTests μ (shift (stride n)) (fun z => z 0) (outer _ n) G q r c :=
  exterior_resampling (T := fun n => shift (stride n))
    (V := fun n => neighbors n) (m := history A) (M := outer A)
    (fun _ => ⟨measurable_shift _,inv _⟩) finite_horizons increasing exhausted positive
    pos qs he nr sr

theorem outside_cut (p : Process A) (hp : p.Positive)
    {q : A → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path A), MeasurableSet G ∧ p.law.real Gᶜ < ε ∧
        OutsideTests p.law (shift (stride n)) (fun z => z 0) (outer _ n) G q r c := by
  refine outside_positive p.stationary ?_ pos qs he nr sr
  filter_upwards [p.finite_energy hp] with x h
  intro a
  have eq : occurrence 0 (fun _ : Fin 1 => a) = {z : Path A | z 0 = a} := by
    ext y
    simp [occurrence]
  have positive := h 0 1 (fun _ => a)
  rw [Process.posterior,eq] at positive
  exact positive

theorem outside_blocks (p : Process A) (hp : p.Positive) (k : ℕ)
    {q : Word A k → ℝ} (pos : ∀ a, 0 < q a) (qs : ∑ a, q a = 1)
    {ε r : ℝ} (he : 0 < ε) (nr : 0 ≤ r) (sr : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      ∃ G : Set (Path (Word A k)), MeasurableSet G ∧ (p.blocked k).law.real Gᶜ < ε ∧
        OutsideTests (p.blocked k).law (shift (stride n)) (fun z => z 0) (outer _ n) G q r c :=
  outside_cut (p.blocked k) (p.positive_blocks hp k) pos qs he nr sr

end CutOverlaps.Slots
