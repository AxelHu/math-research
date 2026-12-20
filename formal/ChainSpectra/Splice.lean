import ChainSpectra.Accumulation

/-! Splicing two sets by a fixed partition of their coordinates. -/

open Set Topology
namespace ChainSpectra

variable {I : Type*}

def splice (B s t : Set I) := {i | i ∈ B ∧ i ∈ s ∨ i ∉ B ∧ i ∈ t}

def exchange (B : Set I) (p : Set I × Set I) :=
  (splice B p.1 p.2,splice B p.2 p.1)

theorem continuous_splice (B : Set I) :
    Continuous (fun p : Set I × Set I => splice B p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨s,t⟩
  apply continuousAt_def.mpr
  intro V hv
  obtain ⟨E,he,h⟩ := cube_nhds.mp hv
  apply mem_nhds_prod_iff.mpr
  refine ⟨_,agrees_nhds s he,_,agrees_nhds t he,?_⟩
  rintro ⟨u,v⟩ ⟨hu,hv⟩
  apply h
  intro i hi
  change agrees s u E at hu
  change agrees t v E at hv
  simp only [splice,mem_setOf_eq,hu i hi,hv i hi]

theorem continuous_exchange (B : Set I) : Continuous (exchange B) :=
  (continuous_splice B).prodMk ((continuous_splice B).comp continuous_swap)

theorem splice_twice (B s t : Set I) : splice B (splice B s t) (splice B t s) = s := by
  ext i
  by_cases h : i ∈ B <;> simp [splice,h]

theorem exchange_involutive (B : Set I) : Function.Involutive (exchange B) := by
  rintro ⟨s,t⟩
  exact Prod.ext (splice_twice B s t) (splice_twice B t s)

theorem open_cylinder (i : I) : IsOpen {s : Set I | i ∈ s} := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  exact cube_nhds.mpr ⟨{i},finite_singleton i,fun _ h => (h i rfl).mp hs⟩

end ChainSpectra
