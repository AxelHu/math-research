import ChainSpectra.CompactImage

/-! Finite fibres on each separate coordinate suffice. -/

open Set Topology
namespace ChainSpectra

variable {X Y : Type*} {f : X → Y} {K A : Set X}

def FiniteFibres (f : X → Y) (K : Set X) := ∀ y, {x ∈ K | f x = y}.Finite

theorem FiniteFibres.mono (h : FiniteFibres f K) (ha : A ⊆ K) : FiniteFibres f A := by
  intro y
  exact (h y).subset fun _ hx => ⟨ha hx.1,hx.2⟩

variable [TopologicalSpace X] [T1Space X] [TopologicalSpace Y]

theorem finite_fibre_push (hf : ContinuousOn f K) (hfin : FiniteFibres f K)
    {x : X} (hx : x ∈ K) (ha : A ⊆ K) (hd : x ∈ derivedSet A) :
    f x ∈ derivedSet (f '' A) := by
  apply derived_near.mpr
  intro U hU
  obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hf x hx).preimage_mem_nhdsWithin hU)
  let E := {t ∈ K | f t = f x} \ {x}
  have he : E.Finite := (hfin (f x)).diff
  have ho : Eᶜ ∈ 𝓝 x := he.isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)
  obtain ⟨t,⟨ht,hout⟩,hm,hne⟩ := derived_near.mp hd _ (Filter.inter_mem hV ho)
  exact ⟨f t,hsub ⟨ht,ha hm⟩,⟨t,hm,rfl⟩,fun he => hout ⟨⟨ha hm,he⟩,hne⟩⟩

end ChainSpectra
