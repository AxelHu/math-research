import LatticeRead.Response

/-! # The exact tested identity and its one-letter error -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Weighted

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

namespace Cascade

include D g T

omit [IsProbabilityMeasure η] in
lemma weighted {a : X → ℝ} (ha : Integrable a ν) (i : L) :
    tested ν η f (send m h e i a) = p i *
      (tested ν η (pull e i f) a / 2 + bias η e i f * ∫ x, a x ∂ν) := by
  let v := fun y ↦ offset η (pull e i f) y * a y
  have hi : Integrable v ν := (offset_test (T.next g i) η).multiply ha
  let w := fun y ↦ offset η f (e i y) * a y
  have hm : tested ν η f (send m h e i a) = ∫ y, send m h e i w y ∂ν := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    simp only [send,w,MeasurableEquiv.apply_symm_apply]
    ring
  rw [hm,D.push]
  congr 1
  rw [tested,← integral_div,← integral_const_mul,
    ← integral_add (hi.div_const _) (ha.const_mul _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [w,v,offset,bias,times_two]
  change (f (e i y) - base η f) * a y =
    (2*f (e i y) - 2*base η (f ∘ e i)) * a y / 2 +
      (base η (f ∘ e i) - base η f) * a y
  ring

end Cascade

end Weighted

section OneStep

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

include D g T K
omit [IsProbabilityMeasure η] in
theorem rearrange (t : ℝ) :
    effect ν η G F t f =
      (∑ i, p i * (effect ν η G F (t+m i*h) (pull e i f) / 2 +
        bias η e i f * (total ν G F (t+m i*h) - total ν G F t))) -
        tested ν η f (due m h e G F t) := by
  let v := fun i ↦ send m h e i (fun x ↦ F (t+m i*h) (G x))
  let a := fun x ↦ F t (G x)
  have ha : Integrable (fun x ↦ offset η f x * a x) ν :=
    (offset_test T η).multiply (K.finite _)
  have hv (i : L) (_ : i ∈ Finset.univ) :
      Integrable (fun x ↦ offset η f x * v i x) ν :=
    (offset_test T η).multiply (D.finite i (K.finite _))
  have ht : tested ν η f (due m h e G F t) =
      (∑ i, tested ν η f (v i)) - effect ν η G F t f := by
    unfold tested due
    simp_rw [mul_sub,Finset.mul_sum]
    rw [integral_sub (integrable_finset_sum _ hv) ha,integral_finset_sum _ hv]
    rfl
  have hb := g.balance T D.walk
  have hw (i : L) : tested ν η f (v i) = p i *
      (effect ν η G F (t+m i*h) (pull e i f) / 2 +
        bias η e i f * total ν G F (t+m i*h)) :=
    D.weighted g T (K.finite _) i
  rw [ht]
  simp_rw [hw,mul_sub,← add_sub_assoc,mul_sub,Finset.sum_sub_distrib]
  have hz : ∑ i, p i * (bias η e i f * total ν G F t) = 0 := by
    simp_rw [← mul_assoc,← Finset.sum_mul,hb,zero_mul]
  rw [hz]
  ring

end OneStep

section Deviations

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η] (g : Geometry η G p e z R) (T : Test f)
variable (D : Cascade ν G p m h e) (K : Supported L ν G F)

def deviation (p : L → ℝ) (m : L → ℤ) (h : ℝ) (ν η : Measure X) (e : L → X ≃ᵐ X)
    (G : X → ℝ) (F : ℝ → ℝ → ℝ) (t : ℝ) (f : X → ℝ) :=
  effect ν η G F t f - response p m h η e f

include D K g T in
theorem residual_formula (t : ℝ) :
    deviation p m h ν η e G F t f =
      (∑ i, p i * (deviation p m h ν η e G F (t+m i*h) (pull e i f) / 2 +
        bias η e i f * (total ν G F (t+m i*h) - total ν G F t - m i*h))) -
        tested ν η f (due m h e G F t) := by
  rw [deviation,rearrange g T D K,identity g T D.walk h,sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [deviation]
  ring

lemma combine (w : Walk p m) {a b c : L → ℝ} {M E : ℝ}
    (ha : ∀ i, |a i| ≤ M) (hb : ∀ i, |b i| ≤ E) :
    |∑ i, p i * (a i/2 + b i*c i)| ≤ M/2 + E * ∑ i, |c i| := by
  refine weighted_abs w fun i ↦ ?_
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine add_le_add (div_le_div_of_nonneg_right (ha i) (by norm_num)) ?_
  exact mul_le_mul (hb i) (Finset.single_le_sum (f := fun j ↦ |c j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _) ((abs_nonneg _).trans (hb i))

end Deviations

section DriftCost

variable {L : Type*} [Fintype L]
    {p : L → ℝ} {m : L → ℤ} {h : ℝ} {B : ℝ → ℝ}
variable {C H : ℝ → ℝ}

def excess (C : ℝ → ℝ) (t d : ℝ) := C (t+d) - C t - d

def cost (p : L → ℝ) (m : L → ℤ) (h : ℝ) (C : ℝ → ℝ) (R t : ℝ) :=
  2*R*(∑ i, |excess C t (m i*h)|) + 2*R*gap p m h C t

namespace Controlled
variable (w : Walk p m) (u : Controlled p m h C)
include w u

lemma one_jump (x : ℝ) (k : ℤ) :
    Tendsto (fun n : ℤ ↦ excess C (x+n*h) (k*h)) atTop (𝓝 0) := by
  have he := ((u.limit w x).comp (tendsto_atTop_add_const_right atTop k tendsto_id)).sub
    (u.limit w x)
  rw [sub_self] at he
  apply he.congr'
  filter_upwards with n
  simp only [Function.comp_def,id_eq,sample,Int.cast_add,add_mul,excess,add_assoc]
  ring

theorem small_cost (x R : ℝ) :
    Tendsto (fun n : ℤ ↦ cost p m h C R (x+n*h)) atTop (𝓝 0) := by
  have ht := tendsto_finset_sum Finset.univ (fun i _ ↦ (u.one_jump w x (m i)).abs)
  have hh := (ht.const_mul (2*R)).add ((u.vanish w x).const_mul (2*R))
  simp only [abs_zero,Finset.sum_const_zero,mul_zero,zero_add] at hh
  exact hh

end Controlled

end DriftCost

end LatticeRead
end
