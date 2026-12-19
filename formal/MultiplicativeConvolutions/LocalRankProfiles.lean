import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
/-! On any nonempty open parameter region, a simultaneous locally constant rank profile exists whenever finitely many bounded integer ranks are lower semicontinuous. Maximizing their sum avoids assuming that their individual maxima already occur at one point. -/
noncomputable section
namespace MultiplicativeConvolutions.LocalRankProfiles
open Set Filter Topology
open scoped Classical
variable {X I : Type*} [TopologicalSpace X] [Fintype I]
theorem locally_constant (Ω : Set X) (hO : IsOpen Ω) (hne : Ω.Nonempty) (r : I→X→ℕ) (B : ℕ)
    (hb : ∀ x∈Ω,∀ i,r i x≤B) (h : ∀ x∈Ω,∀ i,∀ᶠ y in 𝓝 x,r i x≤r i y) :
    ∃ x∈Ω,∀ᶠ y in 𝓝 x,y∈Ω ∧ ∀ i,r i y=r i x:=by
  let s (x : X):=∑ i,r i x
  let V:=(Finset.range (Fintype.card I*B+1)).filter (fun n=>∃ x∈Ω,s x=n)
  have hm (x) (hx : x∈Ω) : s x∈V:=by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),x,hx,rfl⟩
    simpa [s] using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _=>B) (fun i _=>hb x hx i))
  have hV : V.Nonempty:=⟨_,hm _ hne.choose_spec⟩
  obtain ⟨x,hx,hs⟩:=(Finset.mem_filter.mp (V.max'_mem hV)).2
  refine ⟨x,hx,?_⟩
  filter_upwards [hO.mem_nhds hx,eventually_all.mpr (h x hx)] with y hy hy'
  refine ⟨hy,fun i=>Nat.le_antisymm ?_ (hy' i)⟩
  by_contra! hn
  have hlt : s x<s y:=Finset.sum_lt_sum (fun j _=>hy' j) ⟨i,Finset.mem_univ _,hn⟩
  exact (not_lt_of_ge (V.le_max' _ (hm y hy))) (hs ▸ hlt)
end MultiplicativeConvolutions.LocalRankProfiles
