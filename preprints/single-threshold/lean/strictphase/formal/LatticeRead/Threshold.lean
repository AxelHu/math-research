import Interaction.Application
import LatticeRead.Derivatives

/-! # The equality level belongs to the retained mass -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Cutoff

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}

def trim (t x : ℝ) := min x (exp t)

def keep (t x : ℝ) := if x ≤ exp t then x else 0

def high (t x : ℝ) := if exp t < x then exp t else 0

lemma together (t x : ℝ) : trim t x = keep t x + high t x := by
  rcases le_or_gt x (exp t) with h|h
  · simp [trim,keep,high,h,not_lt.mpr h]
  simp [trim,keep,high,h,h.not_ge,h.le]

lemma pieces_nn {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    0 ≤ keep t x ∧ 0 ≤ high t x := by
  constructor
  · unfold keep
    split <;> first | assumption | exact le_rfl
  unfold high
  split <;> positivity

def total (ν : Measure X) (G : X → ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ y, f t (G y) ∂ν

structure Profile (ν : Measure X) (G : X → ℝ) : Prop where
  meas : Measurable G
  pos : ∀ y, 0 ≤ G y
  finite : ∀ t, Integrable (fun y ↦ trim t (G y)) ν

theorem supported {K : Set X} (hm : Measurable G) (hp : ∀ x, 0 ≤ G x)
    (hk : MeasurableSet K) (hf : ν K ≠ ∞) (h : ∀ x, 0 < G x → x ∈ K) : Profile ν G := by
  refine ⟨hm,hp,fun t ↦ ?_⟩
  have hi : Integrable (K.indicator fun _ ↦ exp t) ν :=
    (integrable_indicator_iff hk).mpr (integrableOn_const hf)
  refine hi.mono_nonneg (hm.min measurable_const).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ le_min (hp x) (exp_pos _).le) ?_
  apply Eventually.of_forall
  intro x
  by_cases he : x ∈ K
  · rw [indicator_of_mem he]
    exact min_le_right _ _
  rw [indicator_of_notMem he]
  exact (min_le_left _ _).trans (le_of_not_gt (mt (h x) he))

namespace Profile
variable (P : Profile ν G)
include P

theorem lower (t : ℝ) : Integrable (fun y ↦ keep t (G y)) ν := by
  have hm : Measurable (fun y ↦ keep t (G y)) :=
    Measurable.ite (measurableSet_le P.meas measurable_const) P.meas measurable_const
  refine (P.finite t).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (pieces_nn (P.pos y) _).1) ?_
  exact Eventually.of_forall fun y ↦ (le_add_of_nonneg_right
    (pieces_nn (P.pos y) t).2).trans_eq (together _ _).symm

theorem upper (t : ℝ) : Integrable (fun y ↦ high t (G y)) ν := by
  have hm : Measurable (fun y ↦ high t (G y)) :=
    Measurable.ite (measurableSet_lt measurable_const P.meas) measurable_const measurable_const
  refine (P.finite t).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun y ↦ (pieces_nn (P.pos y) _).2) ?_
  exact Eventually.of_forall fun y ↦ (le_add_of_nonneg_left
    (pieces_nn (P.pos y) t).1).trans_eq (together _ _).symm

theorem sum (t : ℝ) :
    total ν G trim t = total ν G keep t + total ν G high t := by
  rw [total,total,total,← integral_add (P.lower _) (P.upper _)]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ together _ _)

theorem curve (t : ℝ) :
    total ν G trim t = (Interaction.cap ν (exp t) G).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun y ↦
    le_min (P.pos y) (exp_pos t).le) (P.finite t).aestronglyMeasurable

end Profile

end Cutoff

section AtLevel

lemma keep_mono {x : ℝ} (hx : 0 ≤ x) {t u : ℝ} (h : t ≤ u) : keep t x ≤ keep u x := by
  by_cases he : x ≤ exp t
  · rw [keep,keep,if_pos he,if_pos (he.trans (exp_le_exp.mpr h))]
  rw [keep,if_neg he]
  exact (pieces_nn hx _).1

lemma fixed_from_right (t x : ℝ) : ∀ᶠ u in 𝓝[≥] t, keep u x = keep t x := by
  by_cases he : x ≤ exp t
  · filter_upwards [self_mem_nhdsWithin] with u hu
    rw [keep,keep,if_pos he,if_pos (he.trans (exp_le_exp.mpr hu))]
  filter_upwards [tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ici t) (Real.continuous_exp.tendsto t) |>.eventually_lt_const (lt_of_not_ge he)]
    with u hu
  rw [keep,keep,if_neg he,if_neg (not_le.mpr hu)]
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}

namespace Profile
variable (P : Profile ν G)
include P

theorem monotone : Monotone (total ν G keep) :=
  fun _ _ h ↦ integral_mono (P.lower _) (P.lower _) fun y ↦ keep_mono (P.pos y) h

theorem right (t : ℝ) : ContinuousWithinAt (total ν G keep) (Ici t) t := by
  refine tendsto_integral_filter_of_dominated_convergence (F := fun u y ↦ keep u (G y))
    (f := fun y ↦ keep t (G y)) (fun y ↦ keep (t+1) (G y))
    (Eventually.of_forall fun u ↦ (P.lower u).aestronglyMeasurable) ?_ (P.lower _) ?_
  · have ht : ∀ᶠ u in 𝓝[≥] t, u < t+1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one t))
    filter_upwards [ht] with u hu
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (pieces_nn (P.pos y) _).1]
    exact keep_mono (P.pos y) hu.le
  exact Eventually.of_forall fun y ↦
    tendsto_const_nhds.congr' ((fixed_from_right t (G y)).mono fun _ he ↦ he.symm)

theorem strict_mass (t : ℝ) :
    total ν G high t = exp t * ν.real {y | exp t < G y} := by
  let E := {y | exp t < G y}
  have he : MeasurableSet E := measurableSet_lt measurable_const P.meas
  have hh : (fun y ↦ high t (G y)) = E.indicator (fun _ ↦ exp t) := by
    ext y
    simp [E,high,Set.indicator]
  rw [total,hh,integral_indicator_const _ he,smul_eq_mul,mul_comm]

end Profile

end AtLevel

section Tails

lemma lower_point (t s x : ℝ) (hs : 0 ≤ s) :
    (exp s - 1) * high (t+s) x ≤ exp s * (trim (t+s) x - trim t x) := by
  have hm : exp t ≤ exp (t+s) := exp_le_exp.mpr (le_add_of_nonneg_right hs)
  by_cases he : exp (t+s) < x
  · rw [high,if_pos he,trim,trim,min_eq_right he.le,min_eq_right (hm.trans he.le),exp_add]
    exact le_of_eq (by ring)
  rw [high,if_neg he,mul_zero]
  exact mul_nonneg (exp_pos _).le (sub_nonneg.mpr (min_le_min le_rfl hm))

lemma upper_point (t s x : ℝ) (hs : 0 ≤ s) :
    trim (t+s) x - trim t x ≤ (exp s - 1) * high t x := by
  have hm : exp t ≤ exp (t+s) := exp_le_exp.mpr (le_add_of_nonneg_right hs)
  rcases le_or_gt x (exp t) with he|he
  · rw [high,if_neg (not_lt.mpr he),trim,trim,min_eq_left he,min_eq_left (he.trans hm)]
    simp
  rw [high,if_pos he,trim,trim,min_eq_right he.le]
  refine (sub_le_sub (min_le_right _ _) (le_refl _)).trans_eq ?_
  rw [exp_add]
  ring
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}

namespace Profile
variable (P : Profile ν G)
include P

theorem intervals : Secants (total ν G trim) (total ν G high) := by
  constructor
  · intro x
    exact integral_nonneg fun y ↦ (pieces_nn (P.pos y) x).2
  · intro x s hs
    rw [total,total,total,← integral_sub (P.finite _) (P.finite _),
      ← integral_const_mul,← integral_const_mul]
    exact integral_mono ((P.upper _).const_mul _)
      (((P.finite _).sub (P.finite _)).const_mul _) fun y ↦ lower_point x s (G y) hs
  intro x s hs
  rw [total,total,total,← integral_sub (P.finite _) (P.finite _),← integral_const_mul]
  exact integral_mono ((P.finite _).sub (P.finite _)) ((P.upper _).const_mul _)
    fun y ↦ upper_point x s (G y) hs

end Profile

end Tails

section Kernels

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}

structure Kernel (L : Type*) [Fintype L] (ν : Measure X) (G : X → ℝ)
    (F : ℝ → ℝ → ℝ) : Prop where
  finite : ∀ t, Integrable (fun x ↦ F t (G x)) ν
  scale : ∀ t d x, F t (exp (-d) * x) = exp (-d) * F (t+d) x
  sum : ∀ (a : L → ℝ), (∀ i, 0 ≤ a i) → ∀ t, F t (∑ i, a i) ≤ ∑ i, F t (a i)

namespace Profile
variable (P : Profile ν G)
include P

theorem cap_test (L : Type*) [Fintype L] : Kernel L ν G trim := by
  refine ⟨P.finite,?_,fun a ha t ↦ sub_nonneg.mp
    (Interaction.loss_nn Finset.univ ha (exp_pos t).le)⟩
  intro t d x
  rw [trim,trim,mul_min_of_nonneg _ _ (exp_pos _).le,← exp_add,
    show -d+(t+d) = t by ring]

theorem low_test (L : Type*) [Fintype L] : Kernel L ν G keep := by
  refine ⟨P.lower,?_,?_⟩
  · intro t d x
    have hh : exp (-d) * x ≤ exp t ↔ x ≤ exp (t+d) := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _),exp_add,mul_comm]
    simp only [keep,hh,mul_ite,mul_zero]
  intro a ha t
  by_cases hs : ∑ i, a i ≤ exp t
  · rw [keep,if_pos hs]
    refine le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact (if_pos ((Finset.single_le_sum (f := a) (fun j _ ↦ ha j)
      (Finset.mem_univ i)).trans hs)).symm
  rw [keep,if_neg hs]
  exact Finset.sum_nonneg fun i _ ↦ (pieces_nn (ha _) _).1

end Profile

end Kernels

end LatticeRead
end
