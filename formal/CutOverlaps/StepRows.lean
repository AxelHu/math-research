import CutOverlaps.StepTilt
import CutOverlaps.CellsKnown

/-! An entropy test on a child cylinder. All scores are multiplied
by the probability of the child, with no assumptions on sibling cells. -/

noncomputable section
open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Step
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def mean (D : Set Ω) (g : Ω → ℝ) := (∫ y in D, g y ∂μ) / μ.real D

def divergence (O : Cells Ω) (T D : Set Ω) :=
  (∫ y in T, score μ D O (blank Ω) y ∂μ) - entropy μ T O (blank Ω)

variable {D T : Set Ω} {O : Cells Ω} {g : Ω → ℝ} {t : ℝ}

theorem divergence_nonneg (hD : MeasurableSet D) (hT : MeasurableSet T) (sub : T ⊆ D)
    (O : Cells Ω) : 0 ≤ divergence μ O T D :=
  sub_nonneg.mpr (predict μ hT hD sub O fun _ => Subset.rfl)

private theorem integral_table (hT : MeasurableSet T) (known : O.Known g) (v : Set Ω → ℝ)
    (agree : ∀ U ∈ O.parts, ∀ y ∈ U, g y = v U) :
    (∫ y in T, g y ∂μ) = ∑ U ∈ O.parts, μ.real (T ∩ U) * v U := by
  rw [O.integral_sum μ hT (known.integrable μ)]
  refine Finset.sum_congr rfl fun U hu => ?_
  have e : EqOn g (fun _ => v U) (T ∩ U) := fun y hy => agree U hu y hy.2
  rw [setIntegral_congr_fun (hT.inter (O.part_meas hu)) e,setIntegral_const,smul_eq_mul]

theorem tilt (hD : MeasurableSet D) (hT : MeasurableSet T) (sub : T ⊆ D)
    (pT : 0 < μ.real T) (known : O.Known g) (range : ∀ y, g y ∈ Icc 0 1)
    (ht : |t| ≤ 1/2) :
    μ.real T * (t * (mean μ T g - mean μ D g) - 2*t^2) ≤
      divergence μ O T D * Real.log 2 := by
  let v : Set Ω → ℝ := fun U => if e : U.Nonempty then g e.choose else 0
  have agree : ∀ U ∈ O.parts, ∀ y ∈ U, g y = v U := by
    intro U hU y hy
    have h : U.Nonempty := ⟨y,hy⟩
    rw [show v U = g h.choose from dif_pos h]
    exact known h.choose y (by rwa [O.eq_of_mem hU h.choose_spec])
  have bounded (U) (hU : U ∈ O.parts) : v U ∈ Icc 0 1 := by
    obtain ⟨y,hy⟩ := O.represented hU
    rw [← agree U hU y (hy ▸ O.mem y)]
    exact range y
  have same (y) (_ : y ∈ T) : (blank Ω).atPoint y = univ := blank_at y
  unfold mean divergence entropy
  rw [integral_table μ hT known v agree,integral_table μ hD known v agree,
    score_row μ O (blank Ω) hT D univ same,score_row μ O (blank Ω) hT T univ same,
    inter_univ,inter_univ]
  exact tilt_sum O.parts (fun _ _ => measureReal_nonneg)
    (fun _ _ => measureReal_mono (inter_subset_inter sub Subset.rfl)) pT
    (pT.trans_le (measureReal_mono sub)) (O.mass_sum μ hT) (O.mass_sum μ hD) bounded ht

end CutOverlaps.Step
