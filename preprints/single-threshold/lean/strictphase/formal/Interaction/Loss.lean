import Interaction.Change

/-! # Optimal finite loss, its integral and monotonicity -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Deficit

variable {I : Type*} {s : Finset I} {x y : I → ℝ} {R : ℝ}

def different (x : I → ℝ) (i j : I) : ℝ := if i = j then 0 else x i*x j

def off (s : Finset I) (x : I → ℝ) := ∑ i ∈ s, ∑ j ∈ s, different x i j

def loss (s : Finset I) (R : ℝ) (x : I → ℝ) :=
  (∑ i ∈ s, min (x i) R) - min (∑ i ∈ s, x i) R

lemma off_nn (s : Finset I) (hx : ∀ i, 0 ≤ x i) : 0 ≤ off s x := by
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  unfold different
  split
  · exact le_rfl
  · exact mul_nonneg (hx _) (hx _)

lemma off_insert (x : I → ℝ) {i : I} (hi : i ∉ s) :
    off (insert i s) x = off s x + 2*x i*∑ j ∈ s, x j := by
  unfold off
  rw [Finset.sum_insert hi]
  simp_rw [Finset.sum_insert hi]
  rw [Finset.sum_add_distrib]
  have he : ∑ j ∈ s, different x i j = x i * ∑ j ∈ s, x j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ if_neg (show i ≠ j from fun h ↦ hi (h ▸ hj))
  have he' : ∑ j ∈ s, different x j i = (∑ j ∈ s, x j) * x i := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ if_neg (show j ≠ i from fun h ↦ hi (h ▸ hj))
  rw [he,he',show different x i i = 0 from if_pos rfl]
  ring

lemma clipped (s : Finset I) (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ R)
    (hu : ∀ i, x i ≤ R) :
    2*R*((∑ i ∈ s, x i) - R) ≤ off s x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [off,Finset.sum_empty,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  | @insert i s hi ih =>
    rw [off_insert x hi,Finset.sum_insert hi]
    rcases le_total R (∑ j ∈ s, x j) with h | h
    · linarith only [ih,mul_le_mul_of_nonneg_left h (hx i)]
    linarith only [off_nn s hx,mul_nonneg (sub_nonneg.mpr (hu i)) (sub_nonneg.mpr h)]

theorem sharp (s : Finset I) (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ R) :
    2*R*loss s R x ≤ off s (fun i ↦ min (x i) R) := by
  have hh (i) := le_min (hx i) hr
  unfold loss
  rw [min_def (∑ i ∈ s, x i)]
  split
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (Finset.sum_le_sum fun i _ ↦ min_le_left _ _))) (off_nn s hh)
  exact clipped s hh hr (fun i ↦ min_le_right _ _)

end Deficit

section Alter

variable {I : Type*} {s : Finset I} {x y : I → ℝ} {R : ℝ}

lemma loss_nn (s : Finset I) (hx : ∀ i, 0 ≤ x i) (hr : 0 ≤ R) :
    0 ≤ loss s R x := by
  unfold loss
  rw [sub_nonneg]
  by_cases h : ∀ i ∈ s, x i ≤ R
  · exact (min_le_left _ _).trans_eq
      (Finset.sum_congr rfl fun i hi ↦ (min_eq_left (h i hi)).symm)
  push Not at h
  obtain ⟨i,hi,hgt⟩ := h
  refine (min_le_right _ _).trans ?_
  exact (min_eq_right hgt.le).symm.trans_le (Finset.single_le_sum
    (f := fun j ↦ min (x j) R) (fun j _ ↦ le_min (hx j) hr) hi)

lemma loss_mono (s : Finset I) (hm : ∀ i, y i ≤ x i) (R : ℝ) :
    loss s R x ≤ loss s R y + ∑ i ∈ s, (min (x i) R - min (y i) R) := by
  rw [loss,loss,Finset.sum_sub_distrib]
  linarith only [min_le_min_right R (Finset.sum_le_sum (s := s) (fun i _ ↦ hm i))]

lemma off_mono (s : Finset I) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, x i ≤ y i) :
    off s x ≤ off s y := by
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  unfold different
  split
  · exact le_rfl
  exact mul_le_mul (hy _) (hy _) (hx _) ((hx _).trans (hy _))

lemma perturbed (s : Finset I) (hy : ∀ i, 0 ≤ y i) (hm : ∀ i, y i ≤ x i)
    (hr : 0 < R) :
    loss s R x ≤ (2*R)⁻¹ * off s y + ∑ i ∈ s, (min (x i) R - min (y i) R) := by
  apply (loss_mono s hm R).trans
  apply add_le_add_left
  rw [le_inv_mul_iff₀ (by positivity : 0 < 2*R)]
  exact (sharp s hy hr.le).trans (off_mono s (fun i ↦ le_min (hy i) hr.le)
    (fun i ↦ min_le_left _ _))

theorem optimal {R : ℝ} (hr : 0 < R) :
    2*R*loss Finset.univ R (fun _ : Bool ↦ R) =
      off Finset.univ (fun _ : Bool ↦ R) ∧ 0 < loss Finset.univ R (fun _ : Bool ↦ R) := by
  simp [off,different,loss,hr]
  ring

end Alter

section Identity

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}
variable {L : Type*} [Fintype L] {a c : L → X → ℝ}

def charge (ν : Measure X) (R : ℝ) (a : L → X → ℝ) :=
  ∫⁻ x, ENNReal.ofReal (loss Finset.univ R (fun i ↦ a i x)) ∂ν

lemma sum_cap (hr : 0 ≤ R) (hm : ∀ i, Measurable (a i))
    (hp : ∀ i x, 0 ≤ a i x) (ν : Measure X) :
    ∑ i, cap ν R (a i) = cap ν R (fun x ↦ ∑ i, a i x) + charge ν R a := by
  have hsum : Measurable (fun x ↦ ∑ i, a i x) :=
    Finset.measurable_fun_sum _ fun i _ ↦ hm i
  have hmi (i : L) : Measurable (fun x ↦ ENNReal.ofReal (min (a i x) R)) :=
    ((hm i).min measurable_const).ennreal_ofReal
  unfold cap charge
  rw [← lintegral_finset_sum _ (fun i _ ↦ hmi i),
    ← lintegral_add_left ((hsum.min measurable_const).ennreal_ofReal)]
  apply lintegral_congr
  intro x
  have hn (i : L) := hp i x
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ le_min (hn i) hr),
    ← ENNReal.ofReal_add (le_min (Finset.sum_nonneg (fun i _ ↦ hn i)) hr)
      (loss_nn _ hn hr)]
  simp only [loss,add_sub_cancel]

lemma sum_target (hr : 0 ≤ R) (hm : ∀ i, Measurable (a i))
    (hp : ∀ i x, 0 ≤ a i x) (he : ∀ᵐ x ∂ν, f x = ∑ i, a i x) :
    ∑ i, cap ν R (a i) = cap ν R f + charge ν R a := by
  rw [sum_cap hr hm hp]
  congr 1
  exact lintegral_congr_ae (he.mono fun _ h ↦ congrArg (fun t : ℝ ↦ ENNReal.ofReal (min t R)) h.symm)

end Identity

section Interactions

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}
variable {L : Type*} [Fintype L] {a c : L → X → ℝ}

def crossSum (L : Type*) [Fintype L] (B : L → L → ℝ≥0∞) :=
  ∑ i, ∑ j, if i = j then 0 else B i j

lemma charge_bound (hr : 0 < R) (hm : ∀ i, Measurable (a i))
    (hp : ∀ i x, 0 ≤ a i x) (B : L → L → ℝ≥0∞)
    (hh : ∀ i j, i ≠ j →
      (∫⁻ x, ENNReal.ofReal (a i x) * ENNReal.ofReal (a j x) ∂ν) ≤ B i j) :
    charge ν R a ≤ ENNReal.ofReal (2*R)⁻¹ * crossSum L B := by
  let g (i j : L) (x : X) := ENNReal.ofReal (different (fun k ↦ a k x) i j)
  have hn (i j : L) (x : X) : 0 ≤ different (fun k ↦ a k x) i j := by
    unfold different
    split
    · exact le_rfl
    exact mul_nonneg (hp _ _) (hp _ _)
  have hg (i j : L) : Measurable (g i j) := by
    unfold g different
    by_cases h : i = j
    · simp [h]
    simp only [if_neg h]
    exact ((hm i).mul (hm j)).ennreal_ofReal
  have hs (i) : Measurable (fun x ↦ ∑ j, g i j x) :=
    Finset.measurable_fun_sum _ fun j _ ↦ hg i j
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (2*R)⁻¹ * ∑ i, ∑ j, g i j x ∂ν := by
      apply lintegral_mono
      intro x
      have hv := sharp Finset.univ (fun i ↦ hp i x) hr.le
      have hi : loss Finset.univ R (fun i ↦ a i x) ≤
          (2*R)⁻¹ * off Finset.univ (fun i ↦ a i x) := by
        rw [le_inv_mul_iff₀ (by positivity : 0 < 2*R)]
        exact hv.trans (off_mono _ (fun i ↦ le_min (hp _ _) hr.le)
          (fun i ↦ min_le_left _ _))
      refine (ENNReal.ofReal_le_ofReal hi).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity),off,
        ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hn i j x)]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hn i j x
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finset_sum _ (fun i _ ↦ hs i)]
      apply mul_le_mul_right
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [lintegral_finset_sum _ (fun j _ ↦ hg i j)]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases e : i = j
      · simp [e,g,different]
      simp only [g,different,if_neg e,ENNReal.ofReal_mul (hp i _)]
      exact hh i j e

end Interactions

section Ratio

variable {I : Type*} {x : I → ℝ} {R S : ℝ}

lemma normalized (s : Finset I) (hx : ∀ i, 0 ≤ x i)
    (hR : 0 ≤ R) (h : R ≤ S) :
    R * loss s S x ≤ S * loss s R x := by
  have hS := hR.trans h
  rcases le_total (∑ i ∈ s, x i) S with hl | hl
  · have he (i) (hi : i ∈ s) : min (x i) S = x i :=
      min_eq_left ((Finset.single_le_sum (fun j _ ↦ hx j) hi).trans hl)
    have hz : loss s S x = 0 := by
      unfold loss
      rw [Finset.sum_congr (s₁ := s) rfl he,min_eq_left hl,sub_self]
    rw [hz,mul_zero]
    exact mul_nonneg hS (loss_nn s hx hR)
  unfold loss
  rw [min_eq_right hl,min_eq_right (h.trans hl),mul_sub,mul_sub,mul_comm R S,
    Finset.mul_sum,Finset.mul_sum]
  apply sub_le_sub_right
  apply Finset.sum_le_sum
  intro i _
  rw [mul_min_of_nonneg _ _ hR,mul_min_of_nonneg _ _ hS,mul_comm R S]
  exact min_le_min (mul_le_mul_of_nonneg_right h (hx i)) le_rfl

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [Fintype I]
    {a : I → X → ℝ}

theorem normalized_charge (ha : ∀ i x, 0 ≤ a i x)
    (hR : 0 ≤ R) (h : R ≤ S) :
    ENNReal.ofReal R * charge ν S a ≤ ENNReal.ofReal S * charge ν R a := by
  unfold charge
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← ENNReal.ofReal_mul hR,← ENNReal.ofReal_mul (hR.trans h)]
  exact ENNReal.ofReal_le_ofReal (normalized _ (fun i ↦ ha i z) hR h)

end Ratio

end Interaction
end
