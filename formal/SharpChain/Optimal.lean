import SharpChain.Replacement
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.BoundedOrder.Basic

/-! A heaviest chain may be chosen to contain both endpoints.
Its outside support admits all the windows required by the graph construction. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α] {K V : Finset α}
variable {r : α → ℕ} {w : α → ℝ}

theorem Heaviest.least_outside (hK : Heaviest K V w) {T : Finset α}
    (ht : T ⊆ K ∪ V) (hc : LinearSet T) :
    ∑ z ∈ V, w z ≤ ∑ z ∈ (K ∪ V) \ T, w z := by
  have h := hK.best T ht hc
  have hsplit := Finset.sum_sdiff ht (f := w)
  rw [Finset.sum_union hK.disjoint] at hsplit
  apply (add_le_add_iff_right (∑ z ∈ K, w z)).mp
  rw [add_comm _ (∑ z ∈ K, w z), ← hsplit]
  exact add_le_add_right h _

section Endpoints

variable [OrderBot α] [OrderTop α]

theorem LinearSet.with_endpoints (hc : LinearSet K) :
    LinearSet (insert ⊥ (insert ⊤ K)) := by
  intro x y hx hy
  simp only [Finset.mem_insert] at hx hy
  rcases hx with rfl | rfl | hx
  · exact Or.inl bot_le
  · exact Or.inr le_top
  rcases hy with rfl | rfl | hy
  · exact Or.inr bot_le
  · exact Or.inl le_top
  exact hc hx hy

/-- Choose the heaviest chain on the given support, allowing two formal
endpoints of zero mass. The ambient order need not be finite. -/
theorem exists_heaviest (S : Finset α) (hb : ⊥ ∈ S) (ht : ⊤ ∈ S)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∃ K V : Finset α, K ∪ V = S ∧ ⊥ ∈ K ∧ ⊤ ∈ K ∧ Heaviest K V w := by
  let chains := S.powerset.filter LinearSet
  have he : (∅ : Finset α) ∈ chains := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    exact fun {_ _} hx => (Finset.notMem_empty _ hx).elim
  obtain ⟨T, hT, hmax⟩ := chains.exists_max_image (fun U => ∑ x ∈ U, w x) ⟨∅, he⟩
  obtain ⟨hts, htc⟩ := Finset.mem_filter.mp hT
  let K := insert (⊥ : α) (insert ⊤ T)
  have hsub : K ⊆ S :=
    Finset.insert_subset hb (Finset.insert_subset ht (Finset.mem_powerset.mp hts))
  have hTK : T ⊆ K := by
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
  have hle : ∑ x ∈ T, w x ≤ ∑ x ∈ K, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg hTK (fun x h _ => hw x (hsub h))
  have hu : K ∪ (S \ K) = S := Finset.union_sdiff_of_subset hsub
  refine ⟨K, S \ K, hu, Finset.mem_insert_self _ _,
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), htc.with_endpoints, ?_, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hy).2 hx
  · intro U hs hc
    rw [hu] at hs
    exact (hmax U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, hc⟩)).trans hle

/-- The anchors and both replacement costs are obtained for every outside
point from the chosen chain alone. -/
theorem Heaviest.windows (hK : Heaviest K V w) (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (hr : StrictMono r) : ∃ W : ∀ x ∈ V, Window K x,
      ∀ x, ∀ hx : x ∈ V, w x + (W x hx).down r V w + (W x hx).up r V w ≤
        chainConflict K w x := by
  have he (x : α) (hx : x ∈ V) : Nonempty (Window K x) := by
    have hn : x ∉ K := fun hk => Finset.disjoint_left.mp hK.disjoint hk hx
    apply hK.ordered.window_exists hr hn
    · exact ⟨⊥, hb, lt_of_le_of_ne bot_le (fun eq => hn (eq ▸ hb))⟩
    · exact ⟨⊤, ht, lt_of_le_of_ne le_top (fun eq => hn (eq.symm ▸ ht))⟩
  let W : ∀ x ∈ V, Window K x := fun x hx => Classical.choice (he x hx)
  exact ⟨W, fun x hx => (W x hx).replacement hK hx r⟩

end Endpoints
end SharpChain
