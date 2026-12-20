import SliceOscillations.Distribution.Returns

/-! The pointwise ergodic average for an integrable real observable on
a finite ergodic system follows by applying the return lemma to two
centered observables. Invertibility is never used. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.ErgodicMean

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Returns Averages.Maximal

variable {X : Type*} {T : X → X} {g : X → ℝ}

def means (T : X → X) (g : X → ℝ) (x : X) := avg (fun i => g (T^[i] x))

theorem split (T : X → X) (g : X → ℝ) (x : X) (k n : ℕ) :
    sums T g x (k+n) = sums T g x k + sums T g (T^[k] x) n := by
  unfold sums
  rw [Finset.sum_range_add]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => ?_)
  rw [Nat.add_comm k j,Function.iterate_add_apply]

theorem prefix_bound {x : X} {k : ℕ} (h : ∀ n, sums T g (T^[k] x) n ≤ 0) :
    ∀ᶠ n in atTop, sums T g x n ≤ sums T g x k := by
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [split]
  exact add_le_of_nonpos_right (h j)

theorem eventually_below {x : X} {k : ℕ} (h : ∀ n, sums T g (T^[k] x) n ≤ 0)
    {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in atTop, means T g x n < ε := by
  have a := (tendsto_const_div_atTop_nhds_zero_nat (sums T g x k)).eventually (gt_mem_nhds p)
  filter_upwards [prefix_bound h,a] with n u v
  rw [means,avg,inv_mul_eq_div]
  exact (div_le_div_of_nonneg_right u (Nat.cast_nonneg _)).trans_lt v

theorem subtract (T : X → X) (g : X → ℝ) (x : X) (b : ℝ) {n : ℕ} (p : 0 < n) :
    means T (fun z => g z-b) x n = means T g x n - b := by
  simp only [means,avg,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    mul_sub,inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem negate (T : X → X) (g : X → ℝ) (x : X) (n : ℕ) :
    means T (-g) x n = - means T g x n := by
  simp only [means,avg,Pi.neg_apply,Finset.sum_neg_distrib,mul_neg]

variable [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]

def mean (μ : Measure X) (g : X → ℝ) := (∫ x, g x ∂μ) / μ.real univ

theorem upper (er : Ergodic T μ) (m : Measurable g) (i : Integrable g μ)
    {ε : ℝ} (p : 0 < ε) : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, means T g x n < mean μ g + ε := by
  let b := mean μ g + ε/2
  have lt : (∫ x, g x - b ∂μ) < 0 := by
    rw [integral_sub i (integrable_const b),integral_const,smul_eq_mul,mul_comm,sub_neg]
    exact (div_lt_iff₀ measureReal_univ_pos).mp
      (show mean μ g < b from lt_add_of_pos_right _ (half_pos p))
  have h := negative er (g := fun z => g z - b)
    (m.sub measurable_const) (i.sub (integrable_const b)) lt
  filter_upwards [h] with x a
  obtain ⟨k,z⟩ := a
  filter_upwards [eventually_below z (half_pos p),eventually_gt_atTop 0] with n u hn
  rw [subtract _ _ _ _ hn] at u
  unfold b at u
  linarith

theorem converge (er : Ergodic T μ) (m : Measurable g) (i : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (means T g x) atTop (𝓝 (mean μ g)) := by
  have estimates (k : ℕ) :=
    (upper er m i (by positivity : 0 < 1/((k:ℝ)+1))).and
      (upper er (g := -g) m.neg i.neg (by positivity : 0 < 1/((k:ℝ)+1)))
  filter_upwards [ae_all_iff.mpr estimates] with x h
  refine Metric.tendsto_nhds.mpr fun ε p => ?_
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt p
  filter_upwards [(h k).1,(h k).2] with n a b
  have neg : mean μ (-g) = - mean μ g := by
    simp only [mean,Pi.neg_apply,integral_neg,neg_div]
  rw [negate,neg] at b
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem integrable (er : Ergodic T μ) (i : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (means T g x) atTop (𝓝 (mean μ g)) := by
  let f := i.aestronglyMeasurable.mk g
  have h : g =ᵐ[μ] f := i.aestronglyMeasurable.ae_eq_mk
  have m : Measurable f := i.aestronglyMeasurable.measurable_mk
  have e : ∀ᵐ x ∂μ, ∀ n : ℕ, g (T^[n] x) = f (T^[n] x) :=
    ae_all_iff.mpr fun n => (power er.toMeasurePreserving n).quasiMeasurePreserving.ae
      (p := fun x => g x = f x) h
  filter_upwards [converge er m (i.congr h),e] with x a b
  have eq : means T g x = means T f x := congrArg avg (funext b)
  have am : mean μ g = mean μ f := congrArg (· / μ.real univ) (integral_congr_ae h)
  rwa [eq,am]

end SliceOscillations.Distribution.ErgodicMean
