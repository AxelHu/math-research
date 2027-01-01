import LatticeRead.Tests

/-! # A convergent iteration for the spatial correction -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Trial

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)

lemma weighted_abs (w : Walk p m) {a : L → ℝ} {b : ℝ} (ha : ∀ i, |a i| ≤ b) :
    |∑ i, p i * a i| ≤ b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i * b := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_pos (w.pos _)]
      exact mul_le_mul_of_nonneg_left (ha _) (w.pos _).le
    _ = _ := by rw [← Finset.sum_mul,w.total,one_mul]

def reach (m : L → ℤ) (h : ℝ) := ∑ i, |(m i:ℝ)*h|

lemma reach_nn (m : L → ℤ) (h : ℝ) : 0 ≤ reach m h :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

lemma fits (m : L → ℤ) (h : ℝ) (i : L) : |(m i:ℝ)*h| ≤ reach m h :=
  Finset.single_le_sum (f := fun j ↦ |(m j:ℝ)*h|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ i)

def trial (p : L → ℝ) (m : L → ℤ) (h : ℝ) (η : Measure X) (e : L → X ≃ᵐ X) :
    ℕ → (X → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => ∑ i, p i * (trial p m h η e n (pull e i f) / 2 + bias η e i f * (m i * h))

def response (p : L → ℝ) (m : L → ℤ) (h : ℝ) (η : Measure X) (e : L → X ≃ᵐ X)
    (f : X → ℝ) := limUnder atTop (fun n ↦ trial p m h η e n f)

include g T

theorem geometric (w : Walk p m) (h : ℝ) (n : ℕ) :
    dist (trial p m h η e n f) (trial p m h η e (n+1) f) ≤
      2*R * reach m h * (1/2)^n := by
  induction n generalizing f with
  | zero =>
    simp only [trial,zero_div,zero_add,dist_zero_left,Real.norm_eq_abs,pow_zero,mul_one]
    refine weighted_abs w fun i ↦ ?_
    rw [abs_mul]
    exact mul_le_mul (g.impulse T _) (fits _ _ _) (abs_nonneg _)
      (mul_nonneg (by norm_num) g.positive)
  | succ n ih =>
    rw [trial,trial,
      Real.dist_eq,← Finset.sum_sub_distrib]
    simp only [← mul_sub,add_sub_add_right_eq_sub,← sub_div]
    apply weighted_abs w
    intro i
    have ht := ih (T.next g i)
    rw [Real.dist_eq] at ht
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),pow_succ]
    linarith only [ht]

end Trial

section Iteration

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
include g T

theorem responds (w : Walk p m) (h : ℝ) :
    Tendsto (fun n ↦ trial p m h η e n f) atTop (𝓝 (response p m h η e f)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) _ (by norm_num) (geometric g T w h)))

theorem response_bound (w : Walk p m) (h : ℝ) :
    |response p m h η e f| ≤ 4*R*reach m h := by
  have ht := dist_le_of_le_geometric_of_tendsto (1/2) _ (by norm_num)
    (geometric g T w h) (responds g T w h) 0
  rw [trial,dist_zero_left,Real.norm_eq_abs,pow_zero] at ht
  exact ht.trans_eq (by norm_num; ring)

theorem identity (w : Walk p m) (h : ℝ) :
    response p m h η e f =
      ∑ i, p i * (response p m h η e (pull e i f) / 2 + bias η e i f * (m i*h)) := by
  have hn : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
  refine tendsto_nhds_unique ((responds g T w h).comp hn) ?_
  simp only [Function.comp_def,trial]
  exact tendsto_finset_sum _ fun i _ ↦ tendsto_const_nhds.mul
    (((responds g (T.next g i) w h).div_const _).add_const _)

end Iteration

section Bias

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}

omit [MetricSpace X] in
lemma trial_step (w : Walk p m) (e : L → X ≃ᵐ X) (η : Measure X) (h : ℝ)
    (f : X → ℝ) (n : ℕ) :
    trial p m h η e (n+1) f =
      ∑ i, p i * (trial p m h η e n (pull e i f) / 2 + base η (f ∘ e i) * (m i*h)) := by
  have he : ∑ i, p i * (base η f * (m i*h)) = 0 := by
    simp_rw [show ∀ i, p i * (base η f * (m i*h)) =
        p i * m i * (base η f * h) from fun _ ↦ by ring]
    rw [← Finset.sum_mul,w.mean,zero_mul]
  rw [trial]
  simp only [bias,sub_mul,← add_sub_assoc,mul_sub,Finset.sum_sub_distrib,he,sub_zero]

end Bias

end LatticeRead
end
