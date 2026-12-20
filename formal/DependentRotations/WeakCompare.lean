import DependentRotations.WeakRealization

/-!
# Uniform comparison with Haar measure on kernel cosets

The group input consists of polynomially many word labels, short nets
of ratios and a bounded coordinate chart. The Hilbert-space input is
a power decay bound on the source cost. The comparison law, number of
cuts and both density constants are independent of the test.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

private theorem label_bounds {t r P m : ℝ} (hm : 1 ≤ m) (hr : 0 ≤ r) (hP : 0 ≤ P)
    (ht : t ≤ m^r) :
    m^P ≤ 2 * m^(r+P) ∧ t*2 ≤ 2 * m^(r+P) ∧ t*m^P ≤ 2 * m^(r+P) := by
  have hr' := Real.one_le_rpow hm hr
  have hp' := Real.one_le_rpow hm hP
  have hq := Real.one_le_rpow hm (add_nonneg hr hP)
  have hpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  rw [Real.rpow_add hpos] at hq ⊢
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · nlinarith

namespace CosetData
variable {I G K α ι : Type*} [Group I] [Group K] [Group G] [MeasurableSpace G]
  {μ : Measure G} {d : G → G → ℝ} (c : CosetData K I μ d)

/-- Only inverse labels relevant at the chosen length are needed. -/
def PolynomialLabels (a : α → K) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ ∀ᶠ m : ℕ in atTop, ∃ s : Finset I,
    (s.card:ℝ) ≤ (m:ℝ)^r ∧
      ∀ w : Fin m → α, c.label (wordValue a (List.ofFn w))⁻¹ ∈ s

variable [Fintype α] [Fintype ι]
  [MeasurableMul G] [TopologicalSpace G] [ContinuousMul G]
  [BorelSpace G] [CompactSpace G] [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {a : α → K} {p : List α → ℝ} {C B A P γ D : ℝ} {b : ℕ} {chart : G → ι → ℝ}

theorem compare (h : WordSource p C) (hf : ∀ w, 0 < p w) (hb : 0 < b)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y,
      sourceCost (c.words a) p b N y ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
    (hn : c.GroupNets a b) (hl : c.PolynomialLabels a)
    (hchart : BoxChart d chart B) (hd : ∀ g, 0 ≤ d 1 g)
    (hi : ∀ x g g', d (x*g) (x*g') = d g g')
    (hm : ∀ r, MeasurableSet (closedBall d 1 r)) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ F : K → ℝ, c.Test F ((m:ℝ)^P) →
        |∑ w, cutLaw p b k m w *
          (F (wordValue a (List.ofFn w))⁻¹ -
            ∫ g, F ((wordValue a (List.ofFn w))⁻¹ * c.incl g) ∂μ)| ≤ (m:ℝ)^(-A) := by
  classical
  obtain ⟨r,hr,hs⟩ := hl
  have hi' (g g' : G) : d g (g*g') = d 1 g' := by simpa only [mul_one] using hi g 1 g'
  obtain ⟨k,hk,hw⟩ := h.uniform hf hb (c.outside a) (c.normalizes a) hγ hD hdrop
    (c.nets hn) hchart hi' hm (FiberFlow.project_bound (μ := μ) (1:I))
    hA (add_nonneg hr hP) (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨k,hk,?_⟩
  filter_upwards [hw, hs, eventually_ge_atTop 1] with m hmix hs hm'
  refine ⟨hmix.1, hmix.2.1, ?_⟩
  intro F hF
  obtain ⟨s,hcard,hlabel⟩ := hs
  obtain ⟨hm₁,hm₂,hm₃⟩ := label_bounds (by exact_mod_cast hm' : (1:ℝ) ≤ m) hr hP hcard
  let kword := fun w : Fin m → α => wordValue a (List.ofFn w)
  have hx := hF.realized kword hlabel hd hi (by positivity) hm₁ hm₂ hm₃
  have hu := hmix.2.2 _ hx
  simpa only [kword, c.inverse_at_one, hF.mean_inverse] using hu

end CosetData
end DependentRotations.Mixing
