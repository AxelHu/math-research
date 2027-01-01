import LatticeRead.Transfer

/-! # Costs of subtracting the stationary mean -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Testing

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}

structure Test (f : X → ℝ) : Prop where
  meas : Measurable f
  bounded : ∃ C, ∀ x, |f x| ≤ C
  lip : ∀ x y, |f x - f y| ≤ dist x y

def pull (e : L → X ≃ᵐ X) (i : L) (f : X → ℝ) := fun y ↦ 2 * f (e i y)

def base (η : Measure X) (f : X → ℝ) := ∫ y, f y ∂η

def offset (η : Measure X) (f : X → ℝ) := fun y ↦ f y - base η f

structure Geometry (η : Measure X) (G : X → ℝ) (p : L → ℝ)
    (e : L → X ≃ᵐ X) (z : X) (R : ℝ) : Prop where
  positive : 0 ≤ R
  law : ∀ f, Test f → base η f = ∑ i, p i * base η (f ∘ e i)
  concentrated : ∀ᵐ x ∂η, dist x z ≤ R
  holds : ∀ x, 0 < G x → dist x z ≤ R
  maps : ∀ i x, dist x z ≤ R → dist (e i x) z ≤ R
  contract : ∀ i x y, 2 * dist (e i x) (e i y) ≤ dist x y

namespace Test
variable (T : Test f)
include T

lemma finite (η : Measure X) [IsFiniteMeasure η] : Integrable f η := by
  obtain ⟨C,hC⟩ := T.bounded
  exact Integrable.of_bound T.meas.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))

lemma multiply {g : X → ℝ} (hg : Integrable g ν) :
    Integrable (fun x ↦ f x * g x) ν := by
  obtain ⟨C,hC⟩ := T.bounded
  exact hg.bdd_mul T.meas.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hC x))

lemma shift (c : ℝ) : Test (fun x ↦ f x - c) := by
  obtain ⟨C,hC⟩ := T.bounded
  refine ⟨T.meas.sub_const _,⟨C+|c|,fun x ↦ ?_⟩,fun x y ↦ ?_⟩
  · exact (abs_sub _ _).trans (add_le_add (hC x) le_rfl)
  simpa only [sub_sub_sub_cancel_right] using T.lip x y

lemma child (g : Geometry η G p e z R) (i : L) : Test (f ∘ e i) := by
  obtain ⟨C,hC⟩ := T.bounded
  refine ⟨T.meas.comp (e i).measurable,⟨C,fun x ↦ hC _⟩,fun x y ↦ ?_⟩
  exact (T.lip _ _).trans (by linarith only [g.contract i x y,dist_nonneg (x := e i x) (y := e i y)])

lemma next (g : Geometry η G p e z R) (i : L) : Test (pull e i f) := by
  obtain ⟨C,hC⟩ := T.bounded
  refine ⟨measurable_const.mul (T.meas.comp (e i).measurable),
    ⟨2*C,fun x ↦ ?_⟩,fun x y ↦ ?_⟩
  · rw [pull,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (hC _) (by norm_num)
  simp only [pull]
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left (T.lip _ _) (by norm_num)).trans (g.contract i x y)

end Test

end Testing

section Amplitude

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)

def bias (η : Measure X) (e : L → X ≃ᵐ X) (i : L) (f : X → ℝ) :=
  base η (f ∘ e i) - base η f

namespace Geometry

include T

lemma translated (c : ℝ) :
    base η (fun x ↦ f x - c) = base η f - c := by
  rw [base,integral_sub (T.finite η) (integrable_const c),integral_const]
  simp [base]

include g

lemma amplitude {x : X} (hx : dist x z ≤ R) : |offset η f x| ≤ 2*R := by
  have ht := norm_integral_le_of_norm_le_const (μ := η) (f := fun y ↦ f y - f x)
    (C := 2*R) (by
      filter_upwards [g.concentrated] with y hy
      rw [Real.norm_eq_abs]
      exact (T.lip _ _).trans ((dist_triangle_right y x z).trans
        (by linarith only [hx,hy])))
  change ‖base η (fun y ↦ f y - f x)‖ ≤ _ at ht
  rw [translated T,Real.norm_eq_abs,abs_sub_comm] at ht
  simpa [offset] using ht

lemma impulse (i : L) : |bias η e i f| ≤ 2*R := by
  have ht := norm_integral_le_of_norm_le_const (μ := η)
    (f := fun y ↦ f (e i y) - base η f)
    (C := 2*R) (by
      filter_upwards [g.concentrated] with y hy
      rw [Real.norm_eq_abs]
      exact g.amplitude T (g.maps i y hy))
  change ‖base η (fun y ↦ (f ∘ e i) y - base η f)‖ ≤ _ at ht
  rw [translated (T.child g i),Real.norm_eq_abs] at ht
  simpa [bias] using ht

omit [IsProbabilityMeasure η] in
lemma balance (w : Walk p m) : ∑ i, p i * bias η e i f = 0 := by
  simp only [bias,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w.total,one_mul]
  exact sub_eq_zero.mpr (g.law f T).symm

end Geometry

end Amplitude

section Tested

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)

def tested (ν η : Measure X) (f a : X → ℝ) := ∫ x, offset η f x * a x ∂ν

def effect (ν η : Measure X) (G : X → ℝ) (F : ℝ → ℝ → ℝ) (t : ℝ) (f : X → ℝ) :=
  tested ν η f (fun x ↦ F t (G x))

omit [Fintype L] [MetricSpace X] in
lemma times_two (η : Measure X) (i : L) (f : X → ℝ) :
    base η (pull e i f) = 2 * base η (f ∘ e i) := by
  exact integral_const_mul 2 (fun y ↦ f (e i y))

include T

lemma offset_test (η : Measure X) : Test (offset η f) := T.shift _

omit [IsProbabilityMeasure η] in
lemma raw {a : X → ℝ} (ha : Integrable a ν) :
    tested ν η f a = (∫ x, f x * a x ∂ν) - base η f * ∫ x, a x ∂ν := by
  rw [tested,← integral_const_mul,← integral_sub (T.multiply ha) (ha.const_mul _)]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ sub_mul _ _ _)

include g

lemma tested_bound {a : X → ℝ} (ha : Integrable a ν)
    (hs : ∀ᵐ x ∂ν, 0 ≤ a x ∧ (a x ≠ 0 → dist x z ≤ R)) :
    |tested ν η f a| ≤ 2*R * ∫ x, a x ∂ν := by
  rw [tested,← Real.norm_eq_abs,← integral_const_mul]
  apply norm_integral_le_of_norm_le (ha.const_mul _)
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hx.1]
  by_cases hz : a x = 0
  · simp [hz]
  exact mul_le_mul_of_nonneg_right (g.amplitude T (hx.2 hz)) hx.1

end Tested

section Vanishing

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}

structure Supported (L : Type*) [Fintype L] (ν : Measure X) (G : X → ℝ)
    (F : ℝ → ℝ → ℝ) : Prop extends Kernel L ν G F where
  nonnegative : ∀ t x, 0 ≤ x → 0 ≤ F t x
  zero : ∀ t, F t 0 = 0

lemma Profile.bound_cap (P : Profile ν G) (L : Type*) [Fintype L] :
    Supported L ν G trim :=
  ⟨P.cap_test L,fun _ _ hx ↦ le_min hx (exp_pos _).le,
    fun _ ↦ min_eq_left (exp_pos _).le⟩

lemma Profile.bound_low (P : Profile ν G) (L : Type*) [Fintype L] :
    Supported L ν G keep :=
  ⟨P.low_test L,fun t _ hx ↦ (pieces_nn hx t).1,fun _ ↦ by simp [keep]⟩

lemma due_zero (D : Cascade ν G p m h e) (K : Supported L ν G F) (t : ℝ) :
    ∀ᵐ x ∂ν, G x = 0 → due m h e G F t x = 0 := by
  filter_upwards [D.split] with x hx
  intro hz
  have ha (i : L) : 0 ≤ exp (-(m i*h))*G ((e i).symm x) :=
    mul_nonneg (exp_pos _).le (D.profile.pos _)
  have hv (i : L) : G ((e i).symm x) = 0 := by
    have hh := (Finset.single_le_sum (f := fun j ↦ exp (-(m j*h))*G ((e j).symm x))
      (fun j _ ↦ ha j) (Finset.mem_univ i)).trans_eq (hx.symm.trans hz)
    exact (mul_eq_zero.mp (le_antisymm hh (ha _))).resolve_left (exp_pos _).ne'
  simp only [due,send,hv,hz,K.zero,mul_zero,Finset.sum_const_zero,sub_zero]

end Vanishing

section Size

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

include D g T K

lemma initial_bound (t : ℝ) :
    |effect ν η G F t f| ≤ 2*R * total ν G F t := by
  apply tested_bound g T (K.finite _)
  apply Eventually.of_forall
  intro x
  refine ⟨K.nonnegative _ _ (D.profile.pos x),fun hx ↦ g.holds _ ?_⟩
  exact lt_of_le_of_ne (D.profile.pos _) (Ne.symm fun he ↦ hx (by rw [he,K.zero]))

lemma residual_bound (t : ℝ) :
    |tested ν η f (due m h e G F t)| ≤ 2*R * gap p m h (total ν G F) t := by
  rw [← D.value K.toKernel]
  apply tested_bound g T (D.finite_due K.toKernel _)
  filter_upwards [D.sign K.toKernel t,due_zero D K t] with x hx hy
  exact ⟨hx,fun hn ↦ g.holds _ (lt_of_le_of_ne (D.profile.pos _) (Ne.symm (mt hy hn)))⟩

end Size

end LatticeRead
end
