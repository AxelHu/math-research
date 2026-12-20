import ConditionalPowers.OriginalReturnTopology
import Mathlib.Topology.Algebra.OpenSubgroup

/-! In a compact group all powers of a sufficiently small element stay
inside any given clopen neighbourhood of the identity. A closed target
hit by such powers at every scale must meet the identity component. -/

noncomputable section
open Set Topology Filter
namespace ConditionalPowers.OriginalRotationTopology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem clopen_trap {U : Set G} (hc : IsClopen U) (hu : 1 ∈ U) :
    ∀ᶠ g : G in 𝓝 1, ∀ n : ℕ, g^n ∈ U := by
  let W := (fun p : G × G => p.1 * p.2) ⁻¹' U
  have hw : IsOpen W := hc.isOpen.preimage continuous_mul
  have hi : ({1} : Set G) ×ˢ U ⊆ W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    change x = 1 at hx
    change x * y ∈ U
    rwa [hx,one_mul]
  obtain ⟨A,B,ha,_,h1,h2,h⟩ := generalized_tube_lemma
    isCompact_singleton hc.isClosed.isCompact hw hi
  filter_upwards [ha.mem_nhds (h1 (mem_singleton _))] with g hg
  intro n
  induction n with
  | zero => rwa [pow_zero]
  | succ n ih =>
    rw [pow_succ']
    exact h (show (g,g^n) ∈ A ×ˢ B from ⟨hg,h2 ih⟩)

omit [IsTopologicalGroup G] in
theorem component_hit [T2Space G] {T : Set G} (closed : IsClosed T)
    (hit : ∀ U : Set G, IsClopen U → 1 ∈ U → (T ∩ U).Nonempty) :
    (T ∩ connectedComponent (1 : G)).Nonempty := by
  rw [connectedComponent_eq_iInter_isClopen]
  apply closed.isCompact.inter_iInter_nonempty _ (fun i => i.2.1.isClosed)
  intro s
  apply hit
  · exact isClopen_biInter_finset (fun i _ => i.2.1)
  · exact mem_iInter₂.mpr fun i _ => i.2.2

theorem power_hit [T2Space G] {T : Set G} (closed : IsClosed T)
    {g : ℕ → G} (lim : Tendsto g atTop (𝓝 1))
    (hits : ∀ᶠ j in atTop, ∃ n : ℕ, (g j)^n ∈ T) :
    (T ∩ connectedComponent (1 : G)).Nonempty := by
  apply component_hit closed
  intro U hc hu
  obtain ⟨j,hj,n,hn⟩ := ((lim.eventually (clopen_trap hc hu)).and hits).exists
  exact ⟨_,hn,hj n⟩

end ConditionalPowers.OriginalRotationTopology
