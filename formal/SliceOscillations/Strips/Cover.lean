import SliceOscillations.Strips.Local
import SliceOscillations.Strips.Spacing

/-! A uniform Assouad covering inequality with centres inside the requested part of the slice. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Cover

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

theorem finite (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ U ∧ F.card ≤ count v y U n ∧
      ∀ x ∈ slice v y ∩ U, ∃ z ∈ F, dist x z ≤ r n := by
  classical
  let I := hit v y U n
  have each (w : ↥I) := mem_hit.mp w.property
  choose f m using each
  refine ⟨Finset.univ.image f,?_,?_,?_⟩
  · intro z hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact (m w).1
  · refine Finset.card_image_le.trans_eq ?_
    rw [Finset.card_univ,Fintype.card_coe]
    rfl
  intro x hx
  obtain ⟨w,a⟩ := mem_iUnion.mp (GPBranchCount.cover v y U n hx)
  refine ⟨_,Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩,?_⟩
  have t := (edist_le_ediam_of_mem a (m w).2).trans (GPBranchCount.small w.val)
  rw [edist_dist] at t
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num : (0:ℝ) ≤ 25)
    (rad_pos n).le)).mp t

theorem uniform (v : Circle) (y : ℝ) (z : ℂ) {δ R : ℝ} (p : 0 < δ) (d : δ ≤ R) :
    ∃ F : Finset ℂ, ↑F ⊆ slice v y ∩ closedBall z R ∧
      (F.card:ℝ) ≤ (13 * Rate.base) * (R/δ)^Rate.power ∧
      ∀ x ∈ slice v y ∩ closedBall z R, ∃ w ∈ F, dist x w ≤ δ := by
  obtain ⟨n,a,b⟩ := Scales.start (p.trans_le d)
  obtain ⟨k,e,h⟩ := Scales.discrete p d a
  obtain ⟨F,c,l,t⟩ := finite v y (closedBall z R) (n+k)
  refine ⟨F,c,?_,?_⟩
  · have r := Rate.pos
    exact (Nat.cast_le.mpr l).trans ((Local.upper v y _ n k).trans
      ((mul_le_of_le_one_left (by positivity)
        (by exact_mod_cast Spacing.single v y z b)).trans h))
  intro x hx
  obtain ⟨w,m,g⟩ := t x hx
  exact ⟨w,m,g.trans e⟩

end SliceOscillations.Strips.Cover
