import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! An exact finite entropy comparison for labels coupled at bounded
displacement. All zero-mass labels are harmless and no lower bound
on any individual probability enters the entropy-loss constant. -/
noncomputable section
namespace ConditionalPowers.EntropyFromLabels
open Finset Real
variable {I J : Type*} [Fintype I] [Fintype J]

def sh (q : ℝ) : ℝ := -q*log q

omit [Fintype I] [Fintype J] in
theorem sh_nonneg (q : ℝ) (h₀ : 0≤q) (h₁ : q≤1) : 0≤sh q :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr h₀) (log_nonpos h₀ h₁)

theorem support_entropy (p : I→ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i=1)
    (S : Finset I) (hs : ∀ i∉S,p i=0)
    {B : ℝ} (hB : 0<B) (hS : (S.card:ℝ)≤B) :
    ∑ i,sh (p i) ≤ log B := by
  classical
  let T := S.filter (fun i=>0<p i)
  have hT (i : I) (hi : i∉T) : p i=0 := by
    by_cases hh : i∈S
    · exact le_antisymm (le_of_not_gt fun h=>hi (mem_filter.mpr ⟨hh,h⟩)) (hp i)
    · exact hs i hh
  have hTp : (∑ i∈T,p i)=1 := by
    rw [← hp1]
    exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>hT i hi)
  have hBudget (i : I) (hi : i∈T) : sh (p i)-p i*log B≤1/B-p i := by
    have hi' := (mem_filter.mp hi).2
    have hh := log_le_sub_one_of_pos (x:=(B*p i)⁻¹) (by positivity)
    rw [log_inv,log_mul hB.ne' hi'.ne'] at hh
    have H := mul_le_mul_of_nonneg_left hh (hp i)
    have e : p i*((B*p i)⁻¹-1)=1/B-p i := by field_simp
    rw [e] at H
    unfold sh
    linarith
  have hTotal := Finset.sum_le_sum hBudget
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul,hTp,one_mul,
      Finset.sum_const,nsmul_eq_mul] at hTotal
  have hC : (T.card:ℝ)*(1/B)≤1 := by
    have h := (show (T.card:ℝ)≤(S.card:ℝ) by exact_mod_cast (Finset.card_le_card (filter_subset _ _))).trans hS
    have H := mul_le_mul_of_nonneg_right h (by positivity : 0≤1/B)
    simpa [ne_of_gt hB] using H
  have hE : (∑ i∈T,sh (p i))=∑ i,sh (p i) :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi=>by rw [hT i hi]; simp [sh])
  rw [hE] at hTotal
  linarith

theorem conditional_entropy_row (w : J→ℝ) (hw : ∀ j,0≤w j) :
    (∑ j, sh (w j)) = sh (∑ j,w j)+(∑ j,w j)*(∑ j, sh (w j/(∑ k,w k))) := by
  let q := ∑ j,w j
  have hq : 0≤q := Finset.sum_nonneg (fun j _=>hw j)
  have hqi (j : J) : w j≤q := Finset.single_le_sum (fun j _=>hw j) (Finset.mem_univ j)
  change (∑ j,sh (w j))=sh q+q*(∑ j,sh (w j/q))
  have h (j : J) : sh (w j)= -w j*log q+q*sh (w j/q) := by
    by_cases hj : w j=0
    · simp [hj,sh]
    · have hj' : 0<w j := (hw j).lt_of_ne' hj
      have hq' := hj'.trans_le (hqi j)
      rw [sh,sh,log_div hj hq'.ne']
      field_simp
      ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_mul,Finset.sum_neg_distrib]
  rfl

theorem row_entropy_bounds (w : J→ℝ) (hw : ∀ j,0≤w j) (S : Finset J)
    (hS : ∀ j∉S,w j=0)
    {B : ℝ} (hB : 0<B) (hCard : (S.card:ℝ)≤B) :
    sh (∑ j,w j) ≤ ∑ j,sh (w j) ∧
    (∑ j,sh (w j)) ≤ sh (∑ j,w j)+(∑ j,w j)*log B := by
  let q := ∑ j,w j
  have hq : 0≤q := Finset.sum_nonneg (fun j _=>hw j)
  have hqi (j : J) : w j≤q := Finset.single_le_sum (fun j _=>hw j) (Finset.mem_univ j)
  rw [conditional_entropy_row w hw]
  change _ ≤ _ ∧ sh q+q*(∑ j,sh (w j/q)) ≤ sh q+q*log B
  refine ⟨le_add_of_nonneg_right (mul_nonneg hq ?_),?_⟩
  · exact Finset.sum_nonneg fun j _=> sh_nonneg _ (div_nonneg (hw j) hq)
      (div_le_one_of_le₀ (hqi j) hq)
  · by_cases hq' : 0<q
    · have h1 : ∑ j,w j/q=1 := by
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ hq'.ne'
      have H := support_entropy (fun j=>w j/q) (fun j=>div_nonneg (hw j) hq) h1
        S (fun j hj=>by simp [hS j hj]) hB hCard
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H hq)
    · simp [le_antisymm (le_of_not_gt hq') hq]

/-- Finite observations linked by target windows differ in entropy
by at most the log of the window cardinality. -/
theorem entropy_from_bounded_labels (P : I→J→ℝ) (hP : ∀ i j,0≤P i j)
    (hProb : ∑ i,∑ j,P i j=1)
    (W : I→Finset J) {B : ℝ} (hB : 0<B)
    (hW : ∀ i,((W i).card:ℝ)≤B) (hS : ∀ i j, j∉W i →P i j=0) :
    (∑ j,sh (∑ i,P i j)) ≤ (∑ i,sh (∑ j,P i j))+log B := by
  classical
  have hLo (j : J) : sh (∑ i,P i j)≤∑ i,sh (P i j) :=
    (row_entropy_bounds (fun i=>P i j) (fun i=>hP i j) Finset.univ
      (fun i hi=>False.elim (hi (Finset.mem_univ i))) (B:=1+Fintype.card I) (by positivity)
      (by simp only [Finset.card_univ]; linarith)).1
  have hHi (i : I) : (∑ j,sh (P i j))≤sh (∑ j,P i j)+(∑ j,P i j)*log B :=
    (row_entropy_bounds (P i) (hP i) (W i) (hS i) hB (hW i)).2
  calc
    _ ≤ ∑ j,∑ i,sh (P i j) := Finset.sum_le_sum fun j _=>hLo j
    _ = ∑ i,∑ j,sh (P i j) := Finset.sum_comm
    _ ≤ ∑ i,(sh (∑ j,P i j)+(∑ j,P i j)*log B) := Finset.sum_le_sum fun i _=>hHi i
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,hProb,one_mul]

end ConditionalPowers.EntropyFromLabels

namespace ConditionalPowers.EntropyFromLabels
open Finset Real
variable {Ω I J : Type*} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def labelMass {L : Type*} [DecidableEq L] (p : Ω→ℝ) (f : Ω→L) (l : L) :=
  ∑ w, if f w=l then p w else 0

theorem labelMass_total {L : Type*} [Fintype L] [DecidableEq L] (p : Ω→ℝ) (f : Ω→L) :
    ∑ l,labelMass p f l=∑ w,p w := by
  unfold labelMass
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]

theorem entropy_of_coupled_labels (p : Ω→ℝ) (f : Ω→I) (g : Ω→J)
    (hp : ∀ i,0≤p i) (h1 : ∑ i,p i=1) (W : I→Finset J) {B : ℝ} (hB : 0<B)
    (hW : ∀ i,((W i).card:ℝ)≤B)
    (hSupport : ∀ w,p w≠0→g w∈W (f w)) :
    (∑ j,sh (labelMass p g j)) ≤ (∑ i,sh (labelMass p f i))+log B := by
  let P (i : I) (j : J) := ∑ w, if f w=i then (if g w=j then p w else 0) else 0
  have hP (i : I) (j : J) : 0≤P i j := by
    unfold P
    apply Finset.sum_nonneg
    intro w _
    split
    · split <;> simp [hp]
    · simp
  have hP₁ (i : I) : ∑ j,P i j=labelMass p f i := by
    unfold P labelMass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : f w=i
    · simp only [h,if_true,Finset.sum_ite_eq,mem_univ]
    · simp [h]
  have hP₂ (j : J) : ∑ i,P i j=labelMass p g j := by
    unfold P labelMass
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq,mem_univ,if_true]
  have hP₀ : ∑ i,∑ j,P i j=1 := by simp only [hP₁,labelMass_total,h1]
  have hSupport' (i : I) (j : J) (h : j∉W i) : P i j=0 := by
    unfold P
    apply Finset.sum_eq_zero
    intro w _
    by_cases hf : f w=i <;> by_cases hg : g w=j <;> simp only [hf,hg,if_true,if_false]
    by_contra hw
    exact h (hf ▸ hg ▸ hSupport w hw)
  simpa only [hP₁,hP₂] using entropy_from_bounded_labels P hP hP₀ W hB hW hSupport'

end ConditionalPowers.EntropyFromLabels
