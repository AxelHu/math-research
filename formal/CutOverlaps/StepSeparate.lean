import CutOverlaps.StepTranslate

/-! Two neighbourhoods of shifts are distinguished by a single
test. The order in which the neighbourhoods are named is immaterial. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Step

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    {μ : Measure X} [IsProbabilityMeasure μ] {x : X → ℤ}
    {α η : ℝ} {d : ℕ}

theorem move_test (hd : 0 < d) (ha : 0 < α) (hη : 0 < η)
    (read : η ≤ contrast μ x d)
    (a b : ℤ) (lo : α * d ≤ |(b:ℝ)-a|) (hi : |(b:ℝ)-a| ≤ η/2 * d) :
    ∃ f : ℤ → ℝ, Probe d f ∧
      η*α/4 ≤ response μ x f b - response μ x f a := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm] at lo hi
    obtain ⟨f,p,e⟩ := this b a lo hi (le_of_not_ge h)
    refine ⟨_,p.flip,?_⟩
    rw [response_flip,response_flip]
    linarith only [e]
  have np : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (Int.cast_le.mpr h)
  rw [abs_of_nonneg np, ← Int.cast_sub] at lo hi
  have p : Probe d (test μ x d) := ⟨test_mem μ x hd,test_dist μ x hd⟩
  obtain ⟨z,hz⟩ := short_translation hd ha hη _
    (p.response_probe μ x) read (b-a) lo hi
  refine ⟨_,p.shift (z-a),?_⟩
  rw [response_shift,response_shift,show b+(z-a) = z+(b-a) by ring,
    show a+(z-a) = z by ring]
  exact hz

theorem close_value {g : ℤ → ℝ} (p : Probe d g) (hd : 0 < d)
    {a b : ℤ} {r : ℝ} (near : |(b:ℝ)-a| ≤ r*d) : |g b-g a| ≤ r :=
  le_of_mul_le_mul_right ((p.2 b a).trans near) (by positivity : (0:ℝ) < d)

theorem separate (hd : 0 < d) (ha : 0 < α) (hη : 0 < η)
    (read : η ≤ contrast μ x d)
    (a b : ℤ) (lo : α * d ≤ |(b:ℝ)-a|) (hi : |(b:ℝ)-a| ≤ η/2 * d) :
    ∃ f : ℤ → ℝ, (∀ z, f z ∈ Icc 0 1) ∧
      ∀ v w : ℤ, |(v:ℝ)-a| ≤ (η*α/16)*d → |(w:ℝ)-b| ≤ (η*α/16)*d →
        η*α/8 ≤ response μ x f w - response μ x f v := by
  obtain ⟨f,p,e⟩ := move_test hd ha hη read a b lo hi
  refine ⟨f,p.1,fun v w hv hw => ?_⟩
  have h := p.response_probe μ x
  have A := (abs_le.mp (close_value h hd hv)).2
  have B := (abs_le.mp (close_value h hd hw)).1
  linarith only [A,B,e]

end CutOverlaps.Step
