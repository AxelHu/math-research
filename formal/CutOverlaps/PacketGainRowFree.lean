import CutOverlaps.PacketGainRowGuard
import CutOverlaps.PacketGainPaths

/-! A single factorization on one record supplies both the target
marginal and independence of every visible template label. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)
open scoped Classical

namespace Source
variable {G : Type} {X : Type*} [Fintype G] (g : q.A → G) (u : q.A → X) {p : X → ℝ}
    (law : Factors q.ν g u (q.prior g) p)
include law

theorem slice_mass (T : Set G) (x : X) :
    q.ν.real (g ⁻¹' T ∩ u ⁻¹' {x}) = q.ν.real (g ⁻¹' T) * p x := by
  let S := (Set.toFinite T).toFinset
  let A (a : G) := g ⁻¹' {a}
  let B (a : G) := A a ∩ u ⁻¹' {x}
  have dis : Set.PairwiseDisjoint (↑S : Set G) A := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne
      ((show g _ = i from hi).symm.trans (show g _ = j from hj))
  have sub : Set.PairwiseDisjoint (↑S : Set G) B :=
    fun _ hi _ hj ne => (dis hi hj ne).mono inter_subset_left inter_subset_left
  have full : (⋃ a ∈ S, A a) = g ⁻¹' T := by
    ext z
    simp [A,S]
  have some' : (⋃ a ∈ S, B a) = g ⁻¹' T ∩ u ⁻¹' {x} := by
    rw [← full]
    ext z
    simp [B,A]
  rw [← some',← full,
    measureReal_biUnion_finset sub (fun _ _ => (Set.toFinite _).measurableSet),
    measureReal_biUnion_finset dis (fun _ _ => (Set.toFinite _).measurableSet),Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => law a x

theorem target_marginal (x : X) : q.ν.real (u ⁻¹' {x}) = p x := by
  simpa only [Set.preimage_univ,univ_inter,probReal_univ,one_mul] using
    q.slice_mass g u law univ x

theorem template_free {R : Cells (Path q.A)} (known : (symbol g).refines R) :
    Separate q.paths (symbol u) R := by
  intro w
  let T := (fun y : Path q.A => g (y 0)) '' R.atPoint w
  let head := fun y : Path q.A => y 0
  have part : R.atPoint w = head ⁻¹' (g ⁻¹' T) := by
    ext y
    refine ⟨fun h => ⟨y,h,rfl⟩,?_⟩
    rintro ⟨z,hz,e⟩
    rw [← R.stable hz]
    exact known z (show y ∈ (symbol g).atPoint z from e.symm)
  have target : (symbol u).atPoint w = head ⁻¹' (u ⁻¹' {u (w 0)}) := rfl
  have eq (S : Set q.A) : q.paths.real (head ⁻¹' S) = q.ν.real S :=
    q.head_map.measureReal_preimage (Set.toFinite S).measurableSet.nullMeasurableSet
  rw [part,target,← preimage_inter,eq,eq,eq,q.slice_mass g u law,q.target_marginal g u law]

end Source
end DistinctPressure.PacketGain
