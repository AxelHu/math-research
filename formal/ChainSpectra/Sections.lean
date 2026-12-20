import ChainSpectra.Rectangle

/-! Separate finite fibres are necessary for commutation on all
compact subrectangles, even if only the first derivative is tested. -/

open Set Order Topology
namespace ChainSpectra

universe u

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
  {K : Set X} {g : X → Z}

theorem finite_if_constant (hc : IsCompact K) {z : Z} (h : ∀ x ∈ K, g x = z)
    (he : derivedSet (g '' K) = g '' derivedSet K) : K.Finite := by
  by_contra hi
  obtain ⟨x,hx,hd⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hc Subset.rfl
  have hz : z ∈ derivedSet (g '' K) := he.symm ▸ (show z ∈ g '' derivedSet K from ⟨x,hd,h x hx⟩)
  obtain ⟨w,_,⟨t,ht,rfl⟩,hne⟩ := derived_near.mp hz _ Filter.univ_mem
  exact hne (h t ht)

variable [TopologicalSpace Y] [T2Space X] [T2Space Y] [T2Space Z]
  {L : Set Y} {f : X × Y → Z}

theorem separate_of_rectangles (hc : IsCompact K) (hd : IsCompact L)
    (hf : ContinuousOn f (K ×ˢ L))
    (h : ∀ A ⊆ K, IsCompact A → ∀ B ⊆ L, IsCompact B →
      derivedSet (f '' (A ×ˢ B)) = f '' derivedSet (A ×ˢ B)) :
    Separate f K L := by
  constructor
  · intro y hy z
    let A := {x ∈ K | f (x,y) = z}
    have hk : A ⊆ K := fun _ hx => hx.1
    have hf' : ContinuousOn (fun t => f (t,y)) K :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht,hy⟩)
    have hs : IsClosed A := hf'.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton
    have ha := hc.of_isClosed_subset hs hk
    have e := h A hk ha {y} (singleton_subset_iff.mpr hy) isCompact_singleton
    have hcon : ∀ p ∈ A ×ˢ ({y} : Set Y), f p = z := by
      rintro ⟨x,t⟩ ⟨hx,ht⟩
      change t = y at ht
      subst t
      exact hx.2
    by_contra hinf
    exact Set.Infinite.prod_left hinf (singleton_nonempty y)
      (finite_if_constant (ha.prod isCompact_singleton) hcon e)
  · intro x hx z
    let B := {y ∈ L | f (x,y) = z}
    have hl : B ⊆ L := fun _ hy => hy.1
    have hf' : ContinuousOn (fun t => f (x,t)) L :=
      hf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩)
    have hs : IsClosed B := hf'.preimage_isClosed_of_isClosed hd.isClosed isClosed_singleton
    have hb := hd.of_isClosed_subset hs hl
    have e := h {x} (singleton_subset_iff.mpr hx) isCompact_singleton B hl hb
    have hcon : ∀ p ∈ ({x} : Set X) ×ˢ B, f p = z := by
      rintro ⟨t,y⟩ ⟨ht,hy⟩
      change t = x at ht
      subst t
      exact hy.2
    by_contra hinf
    exact Set.Infinite.prod_right hinf (singleton_nonempty x)
      (finite_if_constant (isCompact_singleton.prod hb) hcon e)

end ChainSpectra
