import CutOverlaps.StepSquareDetection

/-! A single bounded test on the product lattice. The larger of the
two oscillations selects a coordinate but uses the full joint law. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

def Probe (d : ℕ) (h : GridPoint → ℝ) : Prop :=
  (∀ z, h z ∈ Icc 0 1) ∧ ∀ a b : GridPoint, |h a - h b| * d ≤ gap a b

variable {d : ℕ} {f : GridPoint → ℝ}

theorem Probe.shift (p : Probe d f) (z : GridPoint) : Probe d (fun t => f (t + z)) := by
  refine ⟨fun _ => p.1 _,fun a b => (p.2 _ _).trans_eq ?_⟩
  simp only [gap,Prod.fst_add,Prod.snd_add,Int.cast_add,add_sub_add_right_eq_sub]

theorem Probe.flip (p : Probe d f) : Probe d (fun t => 1 - f t) := by
  refine ⟨fun z => ⟨by linarith [(p.1 z).2],by linarith [(p.1 z).1]⟩,fun a b => ?_⟩
  rw [sub_sub_sub_cancel_left]
  simpa only [abs_sub_comm (f b)] using p.2 a b

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

theorem Probe.response_probe (p : Probe d f) : Probe d (response μ x f) := by
  refine ⟨response_mem μ x p.1,fun a b => ?_⟩
  have point (y : X) : |f (x y+a) - f (x y+b)| * d ≤ gap a b := by
    simpa only [gap,Prod.fst_add,Prod.snd_add,Int.cast_add,add_sub_add_left_eq_sub] using p.2 (x y+a) (x y+b)
  have bound := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (show (fun y => |f (x y+a) - f (x y+b)| * (d:ℝ)) ≤
        fun _ => gap a b from point)
  rw [integral_mul_const,integral_const,probReal_univ,one_smul] at bound
  unfold response
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  exact (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs
    (Nat.cast_nonneg d)).trans bound

omit [MeasurableSingletonClass X] [Finite X] [IsProbabilityMeasure μ] in
theorem response_shift (f : GridPoint → ℝ) (a b : GridPoint) :
    response μ x (fun t => f (t+b)) a = response μ x f (a+b) := by
  simp only [response,add_assoc]

theorem response_flip (f : GridPoint → ℝ) (a : GridPoint) :
    response μ x (fun t => 1 - f t) a = 1 - response μ x f a := by
  simp only [response,integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul]

theorem Probe.swap (p : Probe d f) : Probe d (f ∘ Prod.swap) := by
  refine ⟨fun _ => p.1 _,fun a b => (p.2 a.swap b.swap).trans_eq ?_⟩
  simp only [gap,Prod.fst_swap,Prod.snd_swap,add_comm]

theorem has_probe {η : ℝ} (hd : 0 < d) (high : η ≤ contrast μ x d) :
    ∃ f, Probe d f ∧
      (η ≤ response μ x f ((d:ℤ),0) - response μ x f 0 ∨
       η ≤ response μ x f (0,(d:ℤ)) - response μ x f 0) := by
  have ok (y : X → GridPoint) (e : ℕ) (h : d ≤ e) : Probe d (test μ y d e) :=
    ⟨smooth_mem hd (hd.trans_le h) (fraction_mem μ y d e),
      smooth_bound hd h (fraction_mem μ y d e)⟩
  rcases le_max_iff.mp high with a|b
  · exact ⟨_,ok x d le_rfl,Or.inl a⟩
  have e (g : GridPoint → ℝ) (v : GridPoint) :
      response μ x (g ∘ Prod.swap) v = response μ (Prod.swap ∘ x) g v.swap := rfl
  refine ⟨_,(ok (Prod.swap ∘ x) (d+d) (Nat.le_add_right _ _)).swap,Or.inr ?_⟩
  rw [e,e]
  exact b

end CutOverlaps.Step.Plane
