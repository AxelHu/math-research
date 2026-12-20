import SliceOscillations.Transfer.Hopf

/-! A local absolute Cesàro closure criterion. Convergence is asserted
only on points where the model sequences and the window orbit converge.
No measurability of that pointwise hypothesis is needed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Transfer.Closure

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Forward Averages.Maximal Positive Hopf

variable {X : Type*} {S : Family X} {g : X → ℝ} {U : Set X}
variable {G : X → Prop} {D : ℕ → X → ℝ} {t : ℝ}

def mean (r : ℕ → X → ℝ) (x : X) := avg (fun i => r i x)

def discrepancy (D : ℕ → X → ℝ) (x : X) := avg (fun i => |D i x|)

def broken (S : Family X) (U : Set X) (G : X → Prop) (D : ℕ → X → ℝ) (t : ℝ) :=
  {x | x ∈ U ∧ G x ∧ ∃ᶠ n in atTop,
    t + t * mean (track S (ind U)) x n < discrepancy D x n}

theorem subtract (S : Family X) (g b : X → ℝ) (t : ℝ) (x : X) (n : ℕ) :
    mean (track S (g - t • b)) x n =
      mean (track S g) x n - t * mean (track S b) x n := by
  simp only [mean,avg,track,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

theorem obstruct {x : X} (ht : 0 < t) (a : x ∈ broken S U G D t)
    {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) (c : ∀ i, |D i x| ≤ u i + S i g x) :
    x ∈ U ∩ exceeds (track S (g - t • ind U)) 0 := by
  have e : ∀ᶠ n in atTop, avg u n < t := h.cesaro.eventually (gt_mem_nhds ht)
  obtain ⟨n,b,l⟩ := (a.2.2.and_eventually e).exists
  refine ⟨a.1,n,?_⟩
  change 0 < mean (track S (g - t • ind U)) x n
  rw [subtract]
  have d : discrepancy D x n ≤ avg u n + mean (track S g) x n :=
    Averages.Transfer.comparison c n
  linarith

theorem resolve {x : X} (h : x ∈ U) (good : G x)
    {L : ℝ} (limit : Tendsto (fun i => S i (ind U) x) atTop (𝓝 L))
    (clean : ∀ k : ℕ, x ∉ broken S U G D (1/((k:ℝ)+1))) :
    Tendsto (discrepancy D x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have z : Tendsto (fun k : ℕ => 1/((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨k,hk⟩ := (show ∀ᶠ k : ℕ in atTop,
      1/((k:ℝ)+1) + 1/((k:ℝ)+1)*L < ε from
    (z.add (z.mul_const L)).eventually (gt_mem_nhds (by simpa using hε))).exists
  let t := 1/((k:ℝ)+1)
  have eventual : ∀ᶠ n in atTop, discrepancy D x n ≤ t + t * mean (track S (ind U)) x n := by
    have z' : ¬ ∃ᶠ n in atTop, t + t * mean (track S (ind U)) x n < discrepancy D x n :=
      fun a => clean k ⟨h,good,a⟩
    simpa only [not_frequently,not_lt] using z'
  have small : ∀ᶠ n in atTop, t + t * mean (track S (ind U)) x n < ε :=
    ((limit.cesaro.const_mul t).const_add t).eventually (gt_mem_nhds hk)
  filter_upwards [eventual,small] with n b c
  have nn : 0 ≤ discrepancy D x n :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
  exact b.trans_lt c

variable [MeasurableSpace X] {μ : Measure X}

def Models (μ : Measure X) (S : Family X) (G : X → Prop) (D : ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, Measurable g ∧ Integrable g μ ∧ 0 ≤ g ∧
    (∫ x, g x ∂μ) < ε ∧ ∀ x, G x → ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      ∀ i, |D i x| ≤ u i + S i g x

theorem negligible (s : Conservative μ S) (m : MeasurableSet U) (i : μ U ≠ ∞)
    (models : Models μ S G D) (ht : 0 < t) : μ (broken S U G D t) = 0 := by
  have small : broken S U G D t ⊆ U := fun _ h => h.1
  have f : μ (broken S U G D t) ≠ ∞ := ne_top_of_le_ne_top i (measure_mono small)
  by_contra ne
  have p := ENNReal.toReal_pos ne f
  obtain ⟨g,mg,ig,nn,tiny,ok⟩ := models ((μ (broken S U G D t)).toReal*t) (by positivity)
  have sub : broken S U G D t ⊆ U ∩ exceeds (track S (g - t • ind U)) 0 := by
    intro x hx
    obtain ⟨u,h,c⟩ := ok x hx.2.1
    exact obstruct ht hx h c
  have a := (measure_mono sub).trans (Hopf.weak s m i mg ig nn ht)
  have nn' := integral_nonneg nn (μ := μ)
  have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top a
  rw [ENNReal.toReal_ofReal (div_nonneg nn' ht.le),le_div_iff₀ ht] at q
  exact tiny.not_ge q

theorem absolute (s : Conservative μ S) (m : MeasurableSet U) (i : μ U ≠ ∞)
    (models : Models μ S G D)
    (limit : ∀ x, G x → ∃ L, Tendsto (fun n => S n (ind U) x) atTop (𝓝 L)) :
    ∀ᵐ x ∂μ, x ∈ U → G x → Tendsto (discrepancy D x) atTop (𝓝 0) := by
  have many : ∀ᵐ x ∂μ, ∀ k : ℕ, x ∉ broken S U G D (1/((k:ℝ)+1)) := by
    exact ae_all_iff.mpr fun k => measure_eq_zero_iff_ae_notMem.mp
      (negligible s m i models (by positivity))
  filter_upwards [many] with x h hx good
  obtain ⟨L,l⟩ := limit x good
  exact resolve hx good l h

end SliceOscillations.Transfer.Closure
