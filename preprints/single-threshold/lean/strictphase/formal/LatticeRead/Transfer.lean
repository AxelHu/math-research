import LatticeRead.Threshold

/-! # Two nonnegative residuals with vanishing integrals -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Branches

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}

lemma inverse_volume {f : X ≃ᵐ X} {J : ℝ} (hj : 0 < J)
    (he : ν.map f = ENNReal.ofReal J⁻¹ • ν) :
    ν.map f.symm = ENNReal.ofReal J • ν := by
  have hid : (f.symm : X → X) ∘ f = id := by ext; simp
  calc
    _ = (ENNReal.ofReal J • ν.map f).map f.symm := by
      rw [he,smul_smul,← ENNReal.ofReal_mul hj.le,mul_inv_cancel₀ hj.ne',
        ENNReal.ofReal_one,one_smul]
    _ = _ := by
      rw [Measure.map_smul,Measure.map_map f.symm.measurable f.measurable,hid,Measure.map_id]

structure Cascade (ν : Measure X) (G : X → ℝ) (p : L → ℝ) (m : L → ℤ)
    (h : ℝ) (e : L → X ≃ᵐ X) : Prop where
  walk : Walk p m
  span : 0 < h
  profile : Profile ν G
  volume : ∀ i, ν.map (e i).symm = ENNReal.ofReal (p i * exp (m i * h)) • ν
  split : ∀ᵐ x ∂ν, G x = ∑ i, exp (-(m i * h)) * G ((e i).symm x)

def send (m : L → ℤ) (h : ℝ) (e : L → X ≃ᵐ X) (i : L) (f : X → ℝ) :=
  fun x ↦ exp (-(m i * h)) * f ((e i).symm x)

namespace Cascade
variable (D : Cascade ν G p m h e)
include D

lemma finite {f : X → ℝ} (i : L) (hf : Integrable f ν) :
    Integrable (send m h e i f) ν := by
  have hm : Integrable f (ν.map (e i).symm) := by
    rw [D.volume]
    exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (hm.comp_measurable (e i).symm.measurable).const_mul _

lemma push (i : L) (f : X → ℝ) :
    (∫ y, send m h e i f y ∂ν) = p i * ∫ y, f y ∂ν := by
  unfold send
  rw [integral_const_mul,← integral_map_equiv (e i).symm f,D.volume,integral_smul_measure,
    ENNReal.toReal_ofReal (mul_pos (D.walk.pos _) (exp_pos _)).le,smul_eq_mul,exp_neg]
  field_simp

end Cascade

end Branches

section Difference

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}

def due (m : L → ℤ) (h : ℝ) (e : L → X ≃ᵐ X) (G : X → ℝ) (F : ℝ → ℝ → ℝ)
    (t : ℝ) (x : X) :=
  (∑ i, send m h e i (fun y ↦ F (t + m i * h) (G y)) x) - F t (G x)

def gap (p : L → ℝ) (m : L → ℤ) (h : ℝ) (C : ℝ → ℝ) (t : ℝ) :=
  (∑ i, p i * C (t + m i * h)) - C t

namespace Cascade
variable (D : Cascade ν G p m h e) (K : Kernel L ν G F)
include D K

lemma sign (t : ℝ) : ∀ᵐ x ∂ν, 0 ≤ due m h e G F t x := by
  filter_upwards [D.split] with x hx
  rw [due,sub_nonneg,hx]
  apply (K.sum _ (fun i ↦ mul_nonneg (exp_pos _).le (D.profile.pos _)) t).trans_eq
  exact Finset.sum_congr rfl fun i _ ↦ K.scale _ _ _

lemma finite_due (t : ℝ) : Integrable (due m h e G F t) ν :=
  (integrable_finset_sum _ (fun i _ ↦ D.finite i (K.finite (t+m i*h)))).sub (K.finite _)

lemma value (t : ℝ) :
    ∫ x, due m h e G F t x ∂ν = gap p m h (total ν G F) t := by
  have ha (i : L) (_ : i ∈ Finset.univ) := D.finite i (K.finite (t+m i*h))
  unfold due
  rw [integral_sub (integrable_finset_sum _ ha) (K.finite _),integral_finset_sum _ ha]
  simp only [D.push,gap,total]

theorem under : Below p m h (total ν G F) := by
  intro x
  apply sub_nonneg.mp
  rw [← show _ = (∑ i, p i * total ν G F (x+m i*h)) - total ν G F x from D.value K x]
  exact integral_nonneg_of_ae (D.sign K x)

end Cascade

end Difference

section Costs

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}

namespace Cascade
variable (D : Cascade ν G p m h e)
include D

theorem data {a b : ℝ}
    (hu : ∀ᶠ n in atTop, sample h (total ν G trim) 0 n ≤ a)
    (hl : ∃ᶠ n in atTop, b ≤ sample h (total ν G trim) 0 n) :
    Data p m h (total ν G trim) (total ν G high) (total ν G keep) := by
  have P := D.profile
  have hc := of_window D.walk D.span (D.under (P.cap_test L)) P.intervals.mono
    P.intervals.right hu hl
  exact ⟨D.walk,D.span,hc,small_part D.walk D.span hc P.intervals P.sum
    (D.under (P.low_test L)) P.monotone P.right,P.intervals,P.sum⟩

end Cascade

variable {C : ℝ → ℝ}

theorem Controlled.vanish (w : Walk p m) (u : Controlled p m h C) (x : ℝ) :
    Tendsto (fun n : ℤ ↦ gap p m h C (x+n*h)) atTop (𝓝 0) := by
  let b := sample h C x
  have ht : Tendsto (fun n : ℤ ↦ ∑ i, p i * b (n+m i)) atTop
      (𝓝 (∑ i, p i * limitAt h C x)) := by
    exact tendsto_finset_sum _ fun i _ ↦ tendsto_const_nhds.mul
      ((u.limit w x).comp (tendsto_atTop_add_const_right atTop (m i) tendsto_id))
  rw [← Finset.sum_mul,w.total,one_mul] at ht
  have hh := ht.sub (u.limit w x)
  rw [sub_self] at hh
  apply hh.congr'
  filter_upwards with n
  have he : ∑ i, p i * (((n + m i : ℤ) : ℝ) * h) = n*h := by
    simp_rw [Int.cast_add,add_mul,mul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_mul,w.total,one_mul]
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul,w.mean,zero_mul,add_zero]
  simp only [gap,b,sample,mul_sub,Finset.sum_sub_distrib]
  rw [he]
  simp_rw [Int.cast_add,add_mul,← add_assoc]
  ring

end Costs

end LatticeRead
end
