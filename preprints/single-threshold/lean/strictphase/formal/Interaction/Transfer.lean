import Interaction.Loss

/-! # From pair charges to the actual finite difference -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Transfer

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}
variable {L : Type*} [Fintype L] {a c : L → X → ℝ}

theorem compare_cap (hr : 0 < R) (hm : ∀ i, Measurable (a i))
    (hp : ∀ i x, 0 ≤ a i x) (hs : ∀ᵐ x ∂ν, ∑ i, a i x ≤ f x)
    (B : L → L → ℝ≥0∞)
    (hh : ∀ i j, i ≠ j →
      (∫⁻ x, ENNReal.ofReal (a i x) * ENNReal.ofReal (a j x) ∂ν) ≤ B i j)
    (E : L → ℝ≥0∞) (he : ∀ i, cap ν R (c i) ≤ cap ν R (a i) + E i) :
    ∑ i, cap ν R (c i) - cap ν R f ≤
      ENNReal.ofReal (2*R)⁻¹ * crossSum L B + ∑ i, E i := by
  rw [tsub_le_iff_left,← add_assoc]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ he i)).trans
  rw [Finset.sum_add_distrib,sum_cap hr.le hm hp]
  refine add_le_add (add_le_add ?_ (charge_bound hr hm hp B hh)) le_rfl
  apply lintegral_mono_ae
  filter_upwards [hs] with x hx
  exact ENNReal.ofReal_le_ofReal (min_le_min_right _ hx)

variable {T : Type*} [MeasurableSpace T] {π₀ : Measure T}
    {b : L → L → T → ℝ≥0∞} (hm : ∀ i j, Measurable (b i j))

include hm

lemma cross_meas :
    Measurable (fun t ↦ crossSum L (fun i j ↦ b i j t)) := by
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  by_cases h : i = j
  · simpa only [if_pos h] using (measurable_const : Measurable (fun _ : T ↦ (0:ℝ≥0∞)))
  simp only [if_neg h]
  exact hm i j

lemma cross_average (B : L → L → ℝ≥0∞)
    (hh : ∀ i j, i ≠ j → (∫⁻ t, b i j t ∂π₀) ≤ B i j) :
    (∫⁻ t, crossSum L (fun i j ↦ b i j t) ∂π₀) ≤ crossSum L B := by
  have hg (i j) : Measurable (fun t ↦ if i = j then (0:ℝ≥0∞) else b i j t) := by
    by_cases h : i = j
    · simp [h]
    simp only [if_neg h]
    exact hm i j
  unfold crossSum
  rw [lintegral_finset_sum _ (fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ hg i j)]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [lintegral_finset_sum _ (fun j _ ↦ hg i j)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases h : i = j
  · simp [h]
  simpa only [if_neg h] using hh i j h

end Transfer

section Physical

open BranchLaw RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)} {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] {p : Measure L}
    {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)

def clip (ν : Measure (Space (Fin r)))
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (R : ℝ) (b : L → Space I) :=
  cap ν R (field G b X)

def incoming (ν : Measure (Space (Fin r))) (p : Measure L)
    (A : L → InvertibleMatrix I)
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (R : ℝ) (b : L → Space I) :=
  ∑ i, ENNReal.ofReal (p.real {i}) *
    clip ν G (update A X i) (R * X.jacobian (A i) / p.real {i}) b

def defect (ν : Measure (Space (Fin r))) (p : Measure L)
    (A : L → InvertibleMatrix I)
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (R : ℝ) (b : L → Space I) :=
  incoming ν p A G X R b - clip ν G X R b

def pieces (p : Measure L) (A : L → InvertibleMatrix I)
    (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞)
    (X : Frame I r) (b : L → Space I) (i : L) :=
  place (p.real {i}) (X.jacobian (A i)) (branch A b X i) (field G b (update A X i))

include H

lemma clip_meas (X : Frame I r) (R : ℝ) :
    Measurable (clip ν G X R) :=
  cap_joint (Y := fun b ↦ field G b X) (H.meas X) R

lemma defect_meas (X : Frame I r) (R : ℝ) :
    Measurable (defect ν p A G X R) := by
  refine Measurable.sub ?_ (clip_meas H X R)
  exact Finset.measurable_fun_sum _ fun i _ ↦
    measurable_const.mul (clip_meas H (update A X i) _)

lemma place_sum (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) (R : ℝ) (b : L → Space I) :
    incoming ν p A G X R b = ∑ i, cap ν R (pieces p A G X b i) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (cap_map (hp i) (X.jacobian_pos _) (jacobian ν A b X i)
    (H.meas_at _ _) R).symm

theorem balance_cap (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ R : ℝ, 0 ≤ R → incoming ν p A G X R b =
      clip ν G X R b + charge ν R (pieces p A G X b) := by
  filter_upwards [H.split X] with b hb
  intro R hr
  rw [place_sum H hp]
  exact sum_target hr (fun i ↦ place_meas _ _ _ (H.meas_at _ _))
    (fun i _ ↦ mul_nonneg (div_pos (hp i) (X.jacobian_pos _)).le (field_nn _ _ _ _)) hb

end Physical

section Finite

open BranchLaw RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)} {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
    [MeasurableSpace L] {p : Measure L}
    {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)
variable (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)

include H hρ hl hA

omit [ν.IsAddHaarMeasure] in
lemma clip_small (X : Frame I r) (R : ℝ) (b : L → Space I) :
    clip ν G X R b ≤ ENNReal.ofReal R * ν (closedBall 0 (radius ρ b)) := by
  apply cap_le measurableSet_closedBall
  filter_upwards with x
  intro hx
  obtain ⟨ω,rfl⟩ := H.support X b (lt_of_le_of_ne (field_nn _ _ _ _) (Ne.symm hx))
  exact position_bound hρ hl hA b X ω

lemma clip_finite (X : Frame I r) (R : ℝ) (b : L → Space I) :
    clip ν G X R b ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne) (clip_small H hρ hl hA X R b)

lemma incoming_finite (X : Frame I r) (R : ℝ) (b : L → Space I) :
    incoming ν p A G X R b ≠ ∞ :=
  ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (clip_finite H hρ hl hA _ _ _)

lemma defect_finite (X : Frame I r) (R : ℝ) (b : L → Space I) :
    defect ν p A G X R b ≠ ∞ :=
  ENNReal.sub_ne_top (incoming_finite H hρ hl hA X R b)

theorem exact_charge (hp : ∀ i, 0 < p.real {i}) (X : Frame I r) :
    ∀ᵐ b ∂μ, ∀ R : ℝ, 0 ≤ R → defect ν p A G X R b = charge ν R (pieces p A G X b) ∧
      clip ν G X R b + defect ν p A G X R b = incoming ν p A G X R b := by
  filter_upwards [balance_cap H hp X] with b h
  intro R hr
  have hb := h R hr
  have he := ENNReal.sub_eq_of_eq_add_rev (clip_finite H hρ hl hA X R b) hb
  exact ⟨he,(congrArg (_ + ·) he).trans hb.symm⟩

end Finite

end Interaction
end
