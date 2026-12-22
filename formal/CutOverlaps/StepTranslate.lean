import CutOverlaps.StepDetection

/-! A test which sees translation by d sees any comparable shorter
step after moving its origin. The choice need not be measurable as
the set of prefixes at any one precision is finite. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Step

def Probe (d : ℕ) (h : ℤ → ℝ) : Prop :=
  (∀ z, h z ∈ Icc 0 1) ∧ ∀ a b : ℤ, |h a - h b| * d ≤ |(a:ℝ)-b|

variable {d : ℕ} {f : ℤ → ℝ}

theorem Probe.shift (p : Probe d f) (z : ℤ) : Probe d (fun t => f (t + z)) := by
  refine ⟨fun _ => p.1 _,fun a b => (p.2 _ _).trans_eq ?_⟩
  rw [Int.cast_add,Int.cast_add,add_sub_add_right_eq_sub]

theorem Probe.flip (p : Probe d f) : Probe d (fun t => 1 - f t) := by
  refine ⟨fun z => ⟨by linarith [(p.1 z).2],by linarith [(p.1 z).1]⟩,fun a b => ?_⟩
  rw [sub_sub_sub_cancel_left]
  simpa only [abs_sub_comm (b:ℝ)] using p.2 b a

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → ℤ)

theorem Probe.response_probe (p : Probe d f) : Probe d (response μ x f) := by
  refine ⟨response_mem μ x p.1,fun a b => ?_⟩
  have point (y : X) : |f (x y+a) - f (x y+b)| * d ≤ |(a:ℝ)-b| := by
    simpa only [Int.cast_add,add_sub_add_left_eq_sub] using p.2 (x y+a) (x y+b)
  have bound := integral_mono (μ := μ) Integrable.of_finite Integrable.of_finite
    (show (fun y => |f (x y+a) - f (x y+b)| * (d:ℝ)) ≤
        fun _ => |(a:ℝ)-b| from point)
  rw [integral_mul_const,integral_const,probReal_univ,one_smul] at bound
  unfold response
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  exact (mul_le_mul_of_nonneg_right abs_integral_le_integral_abs
    (Nat.cast_nonneg d)).trans bound

omit [MeasurableSingletonClass X] [Finite X] [IsProbabilityMeasure μ] in
theorem response_shift (f : ℤ → ℝ) (a b : ℤ) :
    response μ x (fun t => f (t+b)) a = response μ x f (a+b) := by
  simp only [response,add_assoc]

theorem response_flip (f : ℤ → ℝ) (a : ℤ) :
    response μ x (fun t => 1 - f t) a = 1 - response μ x f a := by
  simp only [response,integral_sub Integrable.of_finite Integrable.of_finite,
    integral_const,probReal_univ,one_smul]

private theorem advance (g : ℤ → ℝ) (e : ℤ) (r : ℝ)
    (steps : ∀ z : ℤ, g (z+e) - g z ≤ r) (m : ℕ) :
    g (m*e) - g 0 ≤ (m:ℝ)*r := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    linarith only [ih,steps (m*e)]

theorem short_translation {α η : ℝ} (hd : 0 < d) (ha : 0 < α) (hη : 0 < η)
    (g : ℤ → ℝ) (hg : Probe d g) (read : η ≤ g d - g 0)
    (e : ℤ) (lo : α * d ≤ (e:ℝ)) (hi : (e:ℝ) ≤ η/2 * d) :
    ∃ z : ℤ, η*α/4 ≤ g (z+e) - g z := by
  have pos : 0 < (d:ℝ) := by positivity
  have he := (mul_pos ha pos).trans_le lo
  let m := ⌊(d:ℝ) / e⌋₊
  have small : (m:ℝ)*e ≤ d :=
    (le_div_iff₀ he).mp (Nat.floor_le (by positivity))
  have big : (d:ℝ) < ((m:ℝ)+1)*e :=
    (div_lt_iff₀ he).mp (Nat.lt_floor_add_one _)
  have near := hg.2 d (m*e)
  rw [Int.cast_natCast,Int.cast_mul,Int.cast_natCast,abs_of_nonneg (sub_nonneg.mpr small)] at near
  have diff : g d - g (m*e) ≤ η/2 := by
    apply (le_abs_self _).trans
    exact le_of_mul_le_mul_right (near.trans (by linarith only [big,hi])) pos
  have count : (m:ℝ)*α ≤ 1 := by
    apply le_of_mul_le_mul_right _ pos
    rw [one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg m)).trans small
  by_contra! bad
  have path := advance g e (η*α/4) (fun z => (bad z).le) m
  linarith only [read,diff,path,mul_le_mul_of_nonneg_left count hη.le,hη]

end CutOverlaps.Step
