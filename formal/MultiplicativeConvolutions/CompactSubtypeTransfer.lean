import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Compact-subtype and exhaustion identities for outer null sets.
No measurability of the failing set is needed. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactSubtypeTransfer
open MeasureTheory Set
variable {X : Type*} [MeasurableSpace X]

theorem subtype_mass (ν : Measure X) {K : Set X} (hK : MeasurableSet K) (P : X→Prop) :
    (ν.comap ((↑) : K→X)) {x | P x.val}=ν {x∈K | P x} := by
  rw [comap_subtype_coe_apply hK]
  apply congrArg ν
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩;exact ⟨a.2,ha⟩
  · rintro ⟨hx,hP⟩;exact ⟨⟨x,hx⟩,hP,rfl⟩

theorem subtype_real (ν : Measure X) {K : Set X} (hK : MeasurableSet K) (P : X→Prop) :
    (ν.comap ((↑) : K→X)).real {x∈(univ : Set K) | P x.val}=ν.real {x∈K | P x} := by
  simp only [mem_univ,true_and,measureReal_def,subtype_mass ν hK P]

theorem open_null_of_compact_null [TopologicalSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (ν : Measure X) {Ω : Set X} (hΩ : IsOpen Ω) (P : X→Prop)
    (h : ∀ K,IsCompact K→K⊆Ω→ν {x∈K | P x}=0) : ν {x∈Ω | P x}=0 := by
  letI : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  let K (n : ℕ) := ((↑) : Ω→X) '' compactCovering Ω n
  have hc (n) : IsCompact (K n) := (isCompact_compactCovering Ω n).image continuous_subtype_val
  have hs (n) : K n⊆Ω := by rintro x ⟨a,_,rfl⟩;exact a.2
  refine measure_mono_null ?_ (measure_iUnion_null fun n=>h (K n) (hc n) (hs n))
  intro x hx
  obtain ⟨n,hn⟩ := exists_mem_compactCovering (⟨x,hx.1⟩ : Ω)
  exact mem_iUnion.mpr ⟨n,⟨⟨_,hn,rfl⟩,hx.2⟩⟩
end MultiplicativeConvolutions.CompactSubtypeTransfer
