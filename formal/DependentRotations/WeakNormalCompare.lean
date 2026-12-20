import DependentRotations.WeakKernelTest

/-!
# Fixed-length comparison for an extension with compact normal kernel

The two unproved quantitative inputs are the existence of a polylogarithmic
net of group ratios and the decay of the adjacent difference. This result
does not require a chosen section, an operator-valued net, a regularity
assumption across cosets or a polynomial word count as extra data.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

variable {K α ι : Type*} [Fintype α] [Fintype ι] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  (H : Subgroup K) [H.Normal] [CompactSpace H] [MeasurableMul H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (d : K → K → ℝ)
  {a : α → K} {p : List α → ℝ} {C B A P γ D : ℝ} {b : ℕ} {chart : H → ι → ℝ}

theorem compare_normal (hl : ∀ x g h, d (x*g) (x*h) = d g h)
    (hr : ∀ x g h, d (g*x) (h*x) = d g h)
    (hc : Continuous (fun g : H => d 1 g)) (h0 : d 1 1 = 0) (hd : ∀ g : H, 0 ≤ d 1 g)
    (hchart : BoxChart (fun g h : H => d g h) chart B)
    (J : Subgroup (K ⧸ H)) [J.FiniteIndex] [IsMulCommutative J]
    (h : WordSource p C) (hf : ∀ w, 0 < p w) (hb : 0 < b)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y,
      sourceCost ((kernelData H μ d hl hr).words a) p b N y ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
    (hn : (kernelData H μ d hl hr).GroupNets a b) (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ F : K → ℝ, (∀ x, ‖F x‖ ≤ 1) →
        (∀ x : K, ∀ g h : H, ‖F (x*g.val) - F (x*h.val)‖ ≤ d g h * (m:ℝ)^P) →
        |∑ w, cutLaw p b k m w *
          (F (wordValue a (List.ofFn w))⁻¹ -
            ∫ g : H, F ((wordValue a (List.ofFn w))⁻¹ * g.val) ∂μ)| ≤ (m:ℝ)^(-A) := by
  let c := kernelData H μ d hl hr
  have hborel (r : ℝ) :
      MeasurableSet (closedBall (fun g h : H => d g h) 1 r) :=
    measurableSet_le hc.measurable measurable_const
  obtain ⟨k,hk,hw⟩ := c.compare h hf hb hγ hD hdrop hn (c.polynomial_of_finite_index a J)
    hchart hd (fun x g g' => hl x g g') hborel hA hP
  refine ⟨k,hk,?_⟩
  filter_upwards [hw] with m hmix
  exact ⟨hmix.1, hmix.2.1, fun F hF hLip =>
    hmix.2.2 F (kernel_test hl hr hc h0 hF hLip)⟩

end DependentRotations.Mixing
