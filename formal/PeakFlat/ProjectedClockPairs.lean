import PeakFlat.FiniteProjectedClockKernel
import Mathlib.Topology.Algebra.Group.Units

/-! The faithful reduced group is literally the image of clock/operator
pairs. Compactness is only needed on the original log-zero subgroup. -/
noncomputable section
namespace PeakFlat.ProjectedClockPairs
open Set Topology PeakFlat.FiniteProjectedClockKernel PeakFlat.DiscreteRotationGeneration

variable {G B I : Type*} [Group G]

section Pairs
variable [Monoid B]

def pairs (c : G →* Multiplicative ℤ) (ρ : G →* B) : G →* Multiplicative ℤ × Bˣ :=
  c.prod ρ.toHomUnits

abbrev PairGroup (c : G →* Multiplicative ℤ) (ρ : G →* B) := (pairs c ρ).range

def clock (c : G →* Multiplicative ℤ) (ρ : G →* B) : PairGroup c ρ →* Multiplicative ℤ :=
  (MonoidHom.fst _ _).comp (PairGroup c ρ).subtype

def action (c : G →* Multiplicative ℤ) (ρ : G →* B) : PairGroup c ρ →* B :=
  (Units.coeHom B).comp ((MonoidHom.snd _ _).comp (PairGroup c ρ).subtype)

theorem action_faithful_clock_zero (c : G →* Multiplicative ℤ) (ρ : G →* B)
    (x y : (clock c ρ).ker) : action c ρ x=action c ρ y → x=y := by
  intro h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · have hx : clock c ρ x=1 := x.2
    have hy : clock c ρ y=1 := y.2
    exact hx.trans hy.symm
  · apply Units.ext
    exact h

end Pairs

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
variable [NormedRing B] [NormedAlgebra ℝ B]

theorem reduced_pair_clock_finite (c : G →* Multiplicative ℤ) (ρ : G →* B) (hρ : Continuous ρ)
    [CompactSpace c.ker] (hC : ∀ x∈connectedComponent (1:G),ρ x=1) :
    Finite (clock c ρ).ker := by
  let F := (pairs c ρ).rangeRestrict
  have hρ' : Continuous ((action c ρ).comp F) := hρ
  have h' : (clock c ρ).comp F=c := rfl
  letI : CompactSpace (((clock c ρ).comp F).ker) := by rw [h']; infer_instance
  exact finite_projected_kernel F (pairs c ρ).rangeRestrict_surjective (clock c ρ) (action c ρ) hρ' hC
    (action_faithful_clock_zero c ρ)

theorem reduced_pair_group_discrete
    [TopologicalSpace (Multiplicative ℤ)] [DiscreteTopology (Multiplicative ℤ)]
    (c : G →* Multiplicative ℤ) (ρ : G →* B) (hρ : Continuous ρ)
    [CompactSpace c.ker] (hC : ∀ x∈connectedComponent (1:G),ρ x=1) :
    DiscreteTopology (PairGroup c ρ) := by
  letI : IsTopologicalGroup (Multiplicative ℤ) := topologicalGroup_of_discreteTopology
  letI : Finite (clock c ρ).ker := reduced_pair_clock_finite c ρ hρ hC
  have hc : Continuous (clock c ρ) := continuous_fst.comp continuous_subtype_val
  exact discrete_of_finite_clock_fiber _ hc (show ((clock c ρ) ⁻¹' {1}).Finite from ‹Finite (clock c ρ).ker›)

theorem signed_generation_of_reduced_pairs
    [TopologicalSpace (Multiplicative ℤ)] [DiscreteTopology (Multiplicative ℤ)]
    (c : G →* Multiplicative ℤ) (ρ : G →* B) (hρ : Continuous ρ) [CompactSpace c.ker]
    (hC : ∀ x∈connectedComponent (1:G),ρ x=1) (g : I → G)
    (h : Dense (Subgroup.closure (range (fun i=>(pairs c ρ).rangeRestrict (g i))) : Set (PairGroup c ρ))) :
    ∀ x : PairGroup c ρ,∃ w,PeakFlat.DiscreteClockWords.wordGroup
      (fun i=>(pairs c ρ).rangeRestrict (g i)) w=x := by
  letI : DiscreteTopology (PairGroup c ρ) := reduced_pair_group_discrete c ρ hρ hC
  exact signed_words_from_dense_generation _ h

#print axioms reduced_pair_group_discrete
#print axioms signed_generation_of_reduced_pairs
end PeakFlat.ProjectedClockPairs
