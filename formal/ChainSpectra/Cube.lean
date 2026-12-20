import Mathlib.Topology.DerivedSet
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-! Give a family of subsets the topology of the Boolean cube.
The instances are scoped to this library. -/

noncomputable section
open Filter Topology Set
namespace ChainSpectra
open scoped Classical

variable {I : Type*}

def digits (s : Set I) (i : I) := decide (i ∈ s)

theorem digits_bijective : Function.Bijective (digits (I := I)) := by
  constructor
  · intro s t h
    ext i
    simpa [digits] using congrFun h i
  · intro f
    refine ⟨{i | f i = true}, ?_⟩
    ext i
    simp [digits]

scoped instance cubeTopology : TopologicalSpace (Set I) :=
  TopologicalSpace.induced digits inferInstance

theorem digits_embedding : IsEmbedding (digits (I := I)) :=
  ⟨⟨rfl⟩, digits_bijective.1⟩

scoped instance cubeT2 : T2Space (Set I) := digits_embedding.t2Space

scoped instance cubeCompact : CompactSpace (Set I) := by
  constructor
  rw [digits_embedding.isCompact_iff, image_univ, digits_bijective.2.range_eq]
  exact isCompact_univ

def agrees (a b E : Set I) := ∀ i ∈ E, (i ∈ a ↔ i ∈ b)

theorem cube_nhds {s : Set I} {U : Set (Set I)} :
    U ∈ 𝓝 s ↔ ∃ E : Set I, E.Finite ∧ ∀ t, agrees s t E → t ∈ U := by
  rw [digits_embedding.toIsInducing.nhds_eq_comap, nhds_pi, mem_comap]
  constructor
  · rintro ⟨V,hV,hVU⟩
    obtain ⟨F,v,hv,hsub⟩ := Filter.mem_pi'.mp hV
    refine ⟨F, F.finite_toSet, ?_⟩
    intro t ht
    apply hVU
    apply hsub
    intro i hi
    rw [show digits t i = digits s i by simp only [digits, (ht i hi).symm]]
    exact mem_of_mem_nhds (hv i)
  · rintro ⟨E,hE,h⟩
    let v (i : I) : Set Bool := {digits s i}
    refine ⟨E.pi v, Filter.mem_pi'.mpr ⟨hE.toFinset,v,?_,?_⟩,?_⟩
    · intro i
      simp [v, nhds_discrete]
    · rw [hE.coe_toFinset]
    · intro t ht
      apply h
      intro i hi
      have eq : digits t i = digits s i := ht i hi
      simpa [digits, iff_comm] using eq

end ChainSpectra
