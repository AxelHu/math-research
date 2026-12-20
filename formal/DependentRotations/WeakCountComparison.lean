import DependentRotations.WeakCountNets

/-!
# Fixed-letter-count tests on inverse word products

The count visible to the test has the forward sign. Only the rotation
is inverted. The resulting law works simultaneously for all tests on
each coset at each prescribed count.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

variable {K α ι : Type*} [DecidableEq α] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  (H : Subgroup K) [H.Normal] [CompactSpace H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] (d : K → K → ℝ)

omit [DecidableEq α] in
theorem marked_test (hl : ∀ x g h, d (x*g) (x*h) = d g h)
    (hr : ∀ x g h, d (g*x) (h*x) = d g h)
    (hc : Continuous (fun g : H => d 1 g)) (h0 : d 1 1 = 0)
    {F : (α → ℤ) → K → ℝ} {L : ℝ} (hf : ∀ z k, ‖F z k‖ ≤ 1)
    (hLip : ∀ z (k : K) (g h : H), ‖F z (k*g.val) - F z (k*h.val)‖ ≤ d g h * L) :
    ((kernelData H μ d hl hr).marked (Counts α)).Test (readCount F) L := by
  have h (z : α → ℤ) : (kernelData H μ d hl hr).Test (F z) L :=
    kernel_test hl hr hc h0 (hf z) (hLip z)
  refine ⟨fun k => hf _ _, ?_, ?_⟩
  · intro k
    change Continuous fun g : H => F (Multiplicative.toAdd (k.1*1)⁻¹) (k.2*g.val)
    exact (h _).continuous k.2
  · intro k g h'
    exact hLip (Multiplicative.toAdd (k.1*1)⁻¹) k.2 g h'

variable [Fintype α] [Fintype ι] [MeasurableMul H]
  {v : α → K} {p : List α → ℝ} {C B A P γ D : ℝ} {b : ℕ} {chart : H → ι → ℝ}

theorem compare_counts (hl : ∀ x g h, d (x*g) (x*h) = d g h)
    (hr : ∀ x g h, d (g*x) (h*x) = d g h)
    (hc : Continuous (fun g : H => d 1 g)) (h0 : d 1 1 = 0) (hd : ∀ g : H, 0 ≤ d 1 g)
    (hchart : BoxChart (fun g h : H => d g h) chart B)
    (J : Subgroup (K ⧸ H)) [J.FiniteIndex] [IsMulCommutative J]
    (h : WordSource p C) (hf : ∀ w, 0 < p w) (hb : 0 < b)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y,
      sourceCost (((kernelData H μ d hl hr).marked (Counts α)).words (markedLetter v)) p b N y
        ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
    (hn : EqualCountNets H.subtype (fun g h : H => d g h) v b)
    (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ m : ℕ in atTop, Weights (cutLaw p b k m) ∧
      (∀ w : Fin m → α, (C^(2*k))⁻¹ * marginal p m w ≤ cutLaw p b k m w ∧
        cutLaw p b k m w ≤ C^(2*k) * marginal p m w) ∧
      ∀ F : (α → ℤ) → K → ℝ, (∀ z x, ‖F z x‖ ≤ 1) →
        (∀ z (x : K) (g h : H), ‖F z (x*g.val) - F z (x*h.val)‖ ≤ d g h * (m:ℝ)^P) →
        |∑ w, cutLaw p b k m w *
          (F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹ -
            ∫ g : H, F (counts (List.ofFn w)) ((wordValue v (List.ofFn w))⁻¹ * g.val) ∂μ)|
              ≤ (m:ℝ)^(-A) := by
  let c := kernelData H μ d hl hr
  have hborel (r : ℝ) :
      MeasurableSet (closedBall (fun g h : H => d g h) 1 r) :=
    measurableSet_le hc.measurable measurable_const
  obtain ⟨k,hk,hw⟩ := (c.marked (Counts α)).compare h hf hb hγ hD hdrop
    (c.marked_nets hn) (c.marked_polynomial (markedLetter v) J)
    hchart hd (fun x g g' => hl x g g') hborel hA hP
  refine ⟨k,hk,?_⟩
  filter_upwards [hw] with m hmix
  refine ⟨hmix.1, hmix.2.1, ?_⟩
  intro F hF hLip
  have hu := hmix.2.2 _ (marked_test H μ d hl hr hc h0 hF hLip)
  have hi (g : H) : (c.marked (Counts α)).incl g = (1,g.val) := rfl
  simpa only [hi, readCount_inverse, readCount_mul] using hu

end DependentRotations.Mixing
