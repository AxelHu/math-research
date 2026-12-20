import VerticalPrediction.Decoder
import VerticalPrediction.Templates

/-!
# Atomicity from a sequence of finite template forecasts

Each resolution can use new frequencies, polynomial degrees, baseline
tables and unit twists. No choice of compatible minimizers is needed.
-/

namespace VerticalPrediction

open MeasureTheory Filter
noncomputable section

structure Forecast where
  gap : ℕ
  offset : ℕ
  width : ℕ
  degree : Fin width → ℕ
  frequencies : Fin width → ℂ
  twist : ℤ → ℕ → ℂ
  base : ℤ → ℕ → ℂ
  units : ∀ b j, ‖twist b j‖ = 1
  gap_min : 6 ≤ gap
  budget : 3200 * (∑ i, degree i)^2 ≤ 2^gap

namespace Forecast

variable (p : Forecast)

def accepts (b a : ℤ) := fits (p.gap+1) p.offset p.degree p.frequencies
  (p.twist b) (p.base b) a

def decode (b : ℤ) : ℤ := by
  classical
  exact if h : ∃ a, p.accepts b a then (Classical.choose h) % 2 else 0

theorem exact_bit {a b : ℤ} (ha : p.accepts b a) : p.decode b = a % 2 := by
  classical
  have hx : ∃ u, p.accepts b u := ⟨a,ha⟩
  rw [decode, dif_pos hx]
  exact fits_unique (l := 1) rfl p.gap_min p.budget
    (p.units b) (Classical.choose_spec hx) ha

def future (n : ℕ) (x : ℝ) := cell n (shift (p.gap+1) x)

def rejects (n : ℕ) := {x : ℝ | ¬ p.accepts (p.future n x) (cell (p.gap+1) x)}

theorem correct (n : ℕ) (x : ℝ) (hx : x ∉ p.rejects n) :
    p.decode (cell n (shift 1 (shift p.gap x))) = cell 1 (shift p.gap x) := by
  have hh : p.accepts (p.future n x) (cell (p.gap+1) x) := not_not.mp hx
  rw [shift_shift]
  exact (p.exact_bit hh).trans (by simpa only [pow_one] using cell_mod p.gap 1 x)

end Forecast

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem forecast_bound (h : MeasurePreserving (shift 1) μ μ) (p : ℕ → Forecast) (n : ℕ) :
    mistakes μ (fun j => (p j).decode) n ≤ μ.real ((p n).rejects n) := by
  let A := {x | (p n).decode (cell n (shift 1 x)) ≠ cell 1 x}
  have ha : MeasurableSet A :=
    (measurableSet_eq_fun ((measurable_of_countable (p n).decode).comp
      ((cell_measurable n).comp (shift_measurable 1))) (cell_measurable 1)).compl
  change μ.real A ≤ _
  rw [← (shift_preserving h (p n).gap).measureReal_preimage ha.nullMeasurableSet]
  exact measureReal_mono fun x hx =>
    Classical.byContradiction fun hh => hx ((p n).correct n x hh)

theorem forecast_atomic (h : MeasurePreserving (shift 1) μ μ) (p : ℕ → Forecast)
    (hs : Summable (fun n => μ.real ((p n).rejects n))) :
    ∃ S : Set ℝ, S.Countable ∧ μ Sᶜ = 0 :=
  decoder_atomic (d := fun j => (p j).decode) h
    (Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (forecast_bound h p) hs)

end
end VerticalPrediction
