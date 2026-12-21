import SliceWindows.Conditional
import SliceWindows.UniformEpoch

/-!
# From single-event estimates to the cost of a readout

The posterior loss is charged once.  Its excess over a tolerance is
integrated by counting unit levels.  Neither independence across tests
nor an a priori integrability hypothesis is needed.
-/

open Finset Filter MeasureTheory
open scoped ENNReal Classical

noncomputable section

namespace SliceWindows

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A discrete layer bound for nonnegative excesses. -/
theorem excess_integral [IsFiniteMeasure μ] {f : Ω → ℝ} {u C r : ℝ}
    (hf : Measurable f) (hC : 0 ≤ C) (hr : 0 ≤ r) (hr' : r < 1)
    (ht : ∀ j : ℕ, μ.real {x | u+j < f x} ≤ C*r^j) :
    Integrable (fun x => Readout.excess (f x) u) μ ∧
      (∫ x, Readout.excess (f x) u ∂μ) ≤ C * (1-r)⁻¹ := by
  let A (j : ℕ) := {x | u+j < f x}
  have hA (j : ℕ) : MeasurableSet (A j) := measurableSet_lt measurable_const hf
  let I (j : ℕ) : Ω → ℝ≥0∞ := (A j).indicator 1
  have hi (j : ℕ) : AEMeasurable (I j) μ :=
    (measurable_const.indicator (hA j)).aemeasurable
  let g (x : Ω) := Readout.excess (f x) u
  have hg : Measurable g := (hf.sub measurable_const).max measurable_const
  have hnn : 0 ≤ᵐ[μ] g := ae_of_all _ fun _ => le_max_right _ _
  have hp (x : Ω) : ENNReal.ofReal (g x) ≤ ∑' j, I j x := by
    refine (ENNReal.ofReal_le_ofReal (Nat.le_ceil (g x))).trans ?_
    apply le_trans _ (ENNReal.sum_le_tsum (f := fun j => I j x) (range ⌈g x⌉₊))
    have hm (j) (hj : j ∈ range ⌈g x⌉₊) : x ∈ A j := by
      have hj' : (j:ℝ) < max (f x - u) 0 := Nat.lt_ceil.mp (mem_range.mp hj)
      have hh := (lt_max_iff.mp hj').resolve_right (not_lt_of_ge (by positivity))
      exact show u+j < f x by linarith
    rw [sum_congr rfl (fun j hj => Set.indicator_of_mem (hm j hj) (1 : Ω → ℝ≥0∞))]
    simp
  have hbound : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≤ ENNReal.ofReal (C * (1-r)⁻¹) := by
    calc
      _ ≤ ∫⁻ x, ∑' j, I j x ∂μ := lintegral_mono hp
      _ = ∑' j, μ (A j) := by
        rw [lintegral_tsum hi]
        exact tsum_congr fun j => lintegral_indicator_one (hA j)
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (C*r^j) := by
        apply ENNReal.tsum_le_tsum
        intro j
        rw [← ofReal_measureReal (μ := μ) (s := A j)]
        exact ENNReal.ofReal_le_ofReal (ht j)
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity)
          ((summable_geometric_of_lt_one hr hr').mul_left C),
          tsum_mul_left,tsum_geometric_of_lt_one hr hr']
  have hint : Integrable g μ :=
    ⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hnn).2
      (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn] at hbound
  have hpos := sub_pos.mpr hr'
  exact ⟨hint,(ENNReal.ofReal_le_ofReal_iff (show 0 ≤ C * (1-r)⁻¹ by positivity)).1 hbound⟩

/-- The array is set to zero at length 0.  All readout assumptions are only
required at positive lengths. -/
def meter (X : Ω → Readout) (t β ε : ℝ) (i l : ℕ) (z : Ω) : ℝ :=
  if l = 0 then 0 else (X z).cost t β ε i l

def MeanCost (μ : Measure Ω) (X : Ω → Readout) (t β ε : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∃ C : ℝ, ∀ i l : ℕ, Integrable (meter X t β ε i l) μ ∧
    (∫ z, meter X t β ε i l z ∂μ) ≤ C * Real.exp (-a*l)

/-- Single-parent projection exceptions and the two posterior tails.
The tail parameter j is the excess over εl, in units of information. -/
structure TestBounds (μ : Measure Ω) (X : Ω → Readout) (t β ε a C r : ℝ) : Prop where
  rate : 0 < a
  size : 0 ≤ C
  ratio : 0 ≤ r
  decay : r < 1
  flag_meas : ∀ i l, 1 ≤ l → MeasurableSet {z | (X z).Fails t β ε i l}
  failure : ∀ i l, 1 ≤ l →
    μ.real {z | (X z).Fails t β ε i l} ≤ C * Real.exp (-a*l)
  landing_meas : ∀ i l, 1 ≤ l → Measurable fun z => (X z).landing i l
  landing : ∀ i l, 1 ≤ l → ∀ j : ℕ,
    μ.real {z | ε*l+j < (X z).landing i l} ≤ C * Real.exp (-a*l)*r^j
  jump_meas : ∀ i l, 1 ≤ l → Measurable fun z => (X z).jump i l
  jump : ∀ i l, 1 ≤ l → ∀ j : ℕ,
    μ.real {z | ε*l+j < (X z).jump i l} ≤ C * Real.exp (-a*l)*r^j

variable {X : Ω → Readout} {t β ε a C r : ℝ}

theorem TestBounds.meanCost [IsFiniteMeasure μ] (h : TestBounds μ X t β ε a C r)
    (hβ : 0 ≤ β) : MeanCost μ X t β ε := by
  have hC := h.size
  have hpos := sub_pos.mpr h.decay
  refine ⟨a,h.rate, C * (β + 2*(1-r)⁻¹),?_⟩
  intro i l
  by_cases hl : l = 0
  · have hz : meter X t β ε i l = fun _ => 0 := by funext z; simp [meter,hl]
    rw [hz, integral_zero]
    exact ⟨integrable_const _,by positivity⟩
  have hl' : 1 ≤ l := by omega
  have hCe : 0 ≤ C * Real.exp (-a*l) := by positivity
  obtain ⟨hL,hL'⟩ := excess_integral (h.landing_meas i l hl') hCe h.ratio h.decay
    (h.landing i l hl')
  obtain ⟨hB,hB'⟩ := excess_integral (h.jump_meas i l hl') hCe h.ratio h.decay
    (h.jump i l hl')
  have heq : (fun z => (X z).flag t β ε i l) =
      {z | (X z).Fails t β ε i l}.indicator (1 : Ω → ℝ) := by
    funext z
    simp [Readout.flag,Set.indicator]
  have hE : Integrable (fun z => (X z).flag t β ε i l) μ := by
    rw [heq]
    exact (integrable_const (1:ℝ)).indicator (h.flag_meas i l hl')
  have hE' : (∫ z, (X z).flag t β ε i l ∂μ) ≤ C * Real.exp (-a*l) := by
    rw [heq,integral_indicator_one (h.flag_meas i l hl')]
    exact h.failure i l hl'
  have hmeter : meter X t β ε i l = fun z => (X z).cost t β ε i l := by
    funext z
    exact if_neg hl
  rw [hmeter]
  unfold Readout.cost
  have hLB : Integrable (fun z => Readout.excess ((X z).landing i l) (ε*l) +
      Readout.excess ((X z).jump i l) (ε*l)) μ := hL.add hB
  refine ⟨(hE.const_mul β).add (hLB.div_const (l:ℝ)),?_⟩
  rw [integral_add (hE.const_mul β) (hLB.div_const (l:ℝ)), integral_const_mul,
    integral_div, integral_add hL hB]
  have hlr : (1:ℝ) ≤ l := by exact_mod_cast hl'
  have hL0 : 0 ≤ ∫ z, Readout.excess ((X z).landing i l) (ε*l) ∂μ :=
    integral_nonneg fun _ => le_max_right _ _
  have hB0 : 0 ≤ ∫ z, Readout.excess ((X z).jump i l) (ε*l) ∂μ :=
    integral_nonneg fun _ => le_max_right _ _
  linarith [mul_le_mul_of_nonneg_left hE' hβ,
    div_le_self (add_nonneg hL0 hB0) hlr]

end SliceWindows
