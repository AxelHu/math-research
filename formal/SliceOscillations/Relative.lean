import SliceOscillations.WindowDensity

/-! The windows are subsets of the plane, while continuity is measured
relative to the observed fibre. A cylinder can be clopen in that fibre
even when it has empty interior in the plane. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.Relative

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open WindowDensity

def edge (S U : Set ℂ) := closure (S ∩ U) ∩ closure (S ∩ Uᶜ)
def core (S U : Set ℂ) := (closure (S ∩ Uᶜ))ᶜ

structure Law (v : Circle) (y : ℝ) (M : ℝ≥0∞) : Prop where
  finite : M ≠ ∞
  mass : high v y univ = M
  carried : ∀ᵐ z ∂κ v y, z ∈ slice v y
  upper : ∀ A : Set ℂ, IsClosed A → high v y A ≤ M * κ v y A

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞}

theorem split (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    budget v n y ≤ localBudget v U n y + localBudget v Uᶜ n y := by
  classical
  have sub : hit v y univ n ⊆ hit v y U n ∪ hit v y Uᶜ n := by
    intro w hw
    obtain ⟨z,⟨hz,_⟩,hc⟩ := mem_hit.mp hw
    apply Finset.mem_union.mpr
    by_cases h : z ∈ U
    · exact Or.inl (mem_hit.mpr ⟨z,⟨hz,h⟩,hc⟩)
    exact Or.inr (mem_hit.mpr ⟨z,⟨hz,h⟩,hc⟩)
  have cnt : count v y univ n ≤ count v y U n + count v y Uᶜ n :=
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  unfold budget localBudget
  rw [← mul_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cnt) (zero_le _)

theorem law_upper (law : Law v y M) (U : Set ℂ) :
    high v y U ≤ M * κ v y (closure (slice v y ∩ U)) := by
  refine le_trans ?_ (law.upper _ isClosed_closure)
  refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
  have sub : hit v y U n ⊆ hit v y (closure (slice v y ∩ U)) n := by
    intro w hw
    obtain ⟨z,⟨hz,hu⟩,hc⟩ := mem_hit.mp hw
    exact mem_hit.mpr ⟨z,⟨hz,subset_closure ⟨hz,hu⟩⟩,hc⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card sub))
    (zero_le (weight n))

theorem law_lower (law : Law v y M) (U : Set ℂ) :
    M * κ v y (core (slice v y) U) ≤ high v y U := by
  have h : M ≤ high v y U + high v y Uᶜ := by
    rw [← law.mass]
    exact (limsup_le_limsup (Eventually.of_forall (split v y U))).trans
      (UpperLimits.add (fun n => localBudget v U n y) (fun n => localBudget v Uᶜ n y))
  have eq : M * κ v y (core (slice v y) U) +
      M * κ v y (closure (slice v y ∩ Uᶜ)) = M := by
    rw [core,add_comm,complement _ _ isClosed_closure.measurableSet]
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top law.finite (measure_ne_top (κ v y) (closure (slice v y ∩ Uᶜ))))).mp ?_
  rw [eq]
  exact h.trans (add_le_add le_rfl (law_upper law Uᶜ))

theorem squeeze (law : Law v y M) {U : Set ℂ} (null : κ v y (edge (slice v y) U) = 0) :
    κ v y (core (slice v y) U) = κ v y U ∧
      κ v y (closure (slice v y ∩ U)) = κ v y U := by
  have a : κ v y (core (slice v y) U) ≤ κ v y U := by
    refine measure_mono_ae (law.carried.mono fun z hz hu => ?_)
    by_contra no
    exact hu (subset_closure ⟨hz,no⟩)
  have b : κ v y U ≤ κ v y (closure (slice v y ∩ U)) :=
    measure_mono_ae (law.carried.mono fun _ hz hu => subset_closure ⟨hz,hu⟩)
  have sub : closure (slice v y ∩ U) ⊆ core (slice v y) U ∪ edge (slice v y) U := by
    unfold core edge
    tauto_set
  have c := (measure_mono (μ := κ v y) sub).trans (measure_union_le ..)
  rw [null,add_zero] at c
  exact ⟨le_antisymm a (b.trans c),le_antisymm (c.trans a) b⟩

theorem continuity_set (law : Law v y M) {U : Set ℂ} (null : κ v y (edge (slice v y) U) = 0) :
    high v y U = M * κ v y U := by
  obtain ⟨a,b⟩ := squeeze law null
  have h := law_lower law U
  have g := law_upper law U
  rw [a] at h
  rw [b] at g
  exact le_antisymm g h

end SliceOscillations.Relative
