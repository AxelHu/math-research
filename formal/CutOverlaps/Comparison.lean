import CutOverlaps.Endpoints
import CutOverlaps.Sections

/-! Fubini at the two ends of a fixed cylinder. Each endpoint
error is proportional to the original probability of that cylinder. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    (p : Process A) {b : ℕ} {w : Word A b} {x : Path A}
    {ν : Measure (Future A)} [IsProbabilityMeasure ν]
    {L M D ε θ φ : ℝ}

theorem right_domination (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (bound : ∀ E, MeasurableSet E → ν.real E ≤ D * (base p).real E + ε)
    (hx : x ∈ wordEvent w) (hL : 0 ≤ L)
    (good : shift b x ∉ endSet p (rightReading A) L θ)
    {E : Set (Path A)} (hE : MeasurableSet E) (sub : E ⊆ wordEvent w) :
    (right p b ν).real E ≤ D * L * p.law.real E + (D * θ + ε) * p.law.real (wordEvent w) := by
  have mask : ∀ u y, attach b (u,y) ∈ E → u ∈ wordEvent w := by
    intro u y hu
    have e : block 0 b (attach b (u,y)) = w := sub hu
    rwa [before_attach] at e
  have localBound := integrate_sections (ρ := p.law) (μ := base p) (ν := ν)
    (measurable_attach b) hE (word_measurable w) hD hε mask
    (fun _ => bound _ ((measurable_const.prodMk measurable_id) (measurable_attach b hE)))
  change (right p b ν).real E ≤ D * (right p b (base p)).real E + _ at localBound
  rw [right_base,←p.shift_joint] at localBound
  have eq : ((joint p.law 0).map (shift (-(b:ℤ)))).real E =
      (joint p.law 0).real (shift (-(b:ℤ)) ⁻¹' E) := by
    rw [measureReal_def,Measure.map_apply (measurable_shift _) hE,measureReal_def]
  rw [eq] at localBound
  have upper := localized p.cut hL (hE.preimage (measurable_shift (-(b:ℤ))))
    (preimage_mono sub)
  rw [p.shift_measure hE] at upper
  have h := upper.trans (add_le_add le_rfl (right_cost p hx good))
  calc
    _ ≤ _ := localBound
    _ ≤ D * (L * p.law.real E + θ * p.law.real (wordEvent w)) +
          ε * p.law.real (wordEvent w) :=
        add_le_add (mul_le_mul_of_nonneg_left h hD) le_rfl
    _ = _ := by ring

theorem both_domination (hD : 0 ≤ D) (hε : 0 ≤ ε)
    (bound : ∀ E, MeasurableSet E → ν.real E ≤ D * (base p).real E + ε)
    (hx : x ∈ wordEvent w) (hL : 0 ≤ L) (hM : 0 ≤ M) (hθ : 0 ≤ θ)
    (gL : shift b x ∉ endSet p (rightReading A) L θ)
    (gM : x ∉ endSet p (leftReading A) M φ)
    {E : Set (Path A)} (hE : MeasurableSet E) (sub : E ⊆ wordEvent w) :
    (experiment p b ν).real E ≤ D * L * M * p.law.real E +
      (D * L * φ + D * θ + ε) * p.law.real (wordEvent w) := by
  have hs : ∀ u : Path A, Prod.mk u ⁻¹' (splice 0 ⁻¹' E) ⊆ wordEvent w := by
    intro u y hy
    have e : block 0 b (splice 0 (u,y)) = w := sub hy
    rwa [show block 0 b (splice 0 (u,y)) = block 0 b y by
      simpa only [Nat.cast_zero] using after_splice 0 b u y] at e
  have d : 0 ≤ (D * θ + ε) * p.law.real (wordEvent w) :=
    mul_nonneg (add_nonneg (mul_nonneg hD hθ) hε) measureReal_nonneg
  have localBound := integrate_sections (ρ := p.law) (μ := p.law) (ν := right p b ν)
    (measurable_splice 0) hE MeasurableSet.univ (mul_nonneg hD hL) d
    (fun _ _ _ => mem_univ _)
    (fun u => right_domination p hD hε bound hx hL gL
      ((measurable_const.prodMk measurable_id) (measurable_splice 0 hE)) (hs u))
  rw [probReal_univ,mul_one] at localBound
  have h := (localized p.cut hM hE sub).trans (add_le_add le_rfl (left_cost p hx gM))
  calc
    _ ≤ D * L * (joint p.law 0).real E + (D * θ + ε) * p.law.real (wordEvent w) := localBound
    _ ≤ D * L * (M * p.law.real E + φ * p.law.real (wordEvent w)) +
          (D * θ + ε) * p.law.real (wordEvent w) :=
        add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg hD hL)) le_rfl
    _ = _ := by ring

end CutOverlaps
