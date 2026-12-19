import SharpChain.Geometry
import SharpChain.Energy

/-! The two endpoint assumptions in the geometry construction can be
discharged without charging any extra incomparable mass. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [PartialOrder α]

/-- Adding a point comparable with every point of the other set leaves
the oriented incomparable mass unchanged. -/
theorem crossMass_insert (S T : Finset α) (w : α → ℝ) {x : α}
    (hc : ∀ y ∈ T, x ≤ y ∨ y ≤ x) :
    crossMass (insert x S) T w = crossMass S T w := by
  by_cases hx : x ∈ S
  · rw [Finset.insert_eq_of_mem hx]
  rw [crossMass_eq, crossMass_eq, Finset.sum_insert hx]
  have he : ∑ y ∈ T, pairTerm w x y = 0 := by
    exact Finset.sum_eq_zero fun y hy => if_neg fun h => (hc y hy).elim h.2 h.1
  rw [he, zero_add]

variable [OrderBot α] [OrderTop α]

theorem crossMass_endpoints (S : Finset α) (w : α → ℝ) :
    crossMass (insert ⊥ (insert ⊤ S)) (insert ⊥ (insert ⊤ S)) w = crossMass S S w := by
  have h (T : Finset α) : crossMass (insert ⊥ (insert ⊤ S)) T w = crossMass S T w := by
    rw [crossMass_insert _ _ _ (fun _ _ => Or.inl bot_le),
      crossMass_insert _ _ _ (fun _ _ => Or.inr le_top)]
  rw [h, crossMass_comm, h]

variable {K V : Finset α} {r : α → ℕ} {w : α → ℝ}

/-- Outside points are necessarily at internal ranks. -/
theorem Heaviest.internal (hK : Heaviest K V w) (hb : ⊥ ∈ K) (ht : ⊤ ∈ K)
    (hr : StrictMono r) (x : α) (hx : x ∈ V) : 1 ≤ r x ∧ r x < r ⊤ := by
  have hn : x ∉ K := fun h => Finset.disjoint_left.mp hK.disjoint h hx
  have hl : (⊥ : α) < x := lt_of_le_of_ne bot_le (fun e => hn (e ▸ hb))
  have hu : x < (⊤ : α) := lt_of_le_of_ne le_top (fun e => hn (e.symm ▸ ht))
  exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hr hl)), hr hu⟩

/-- A finite support need not contain the endpoints. The chosen chain may
include them, its outside set is exactly the complement in the original
support, and both the minimum and the total pair mass refer to that support. -/
theorem finite_support_geometry (hr : RectRank r) (S : Finset α) (hw : ∀ x, 0 ≤ w x) :
    ∃ (K V : Finset α) (W : ∀ x ∈ V, Window K x),
      LinearSet K ∧ V = S \ K ∧ Heaviest K V w ∧
      (∀ x ∈ V, 1 ≤ r x ∧ r x < r ⊤) ∧
      (∀ T : Finset α, T ⊆ S → LinearSet T → ∑ z ∈ V, w z ≤ ∑ z ∈ S \ T, w z) ∧
      (∑ i ∈ Finset.range (r ⊤ - 1), levelMass V r w (i+1)) = ∑ z ∈ V, w z ∧
      (∑ i ∈ Finset.range (r ⊤ - 1),
        (levelMass V r w (i+1) ^ 2 + levelSquare V r w (i+1))) +
        2 * ∑ i ∈ Finset.range (r ⊤ - 2),
          (adjacent V r w (i+1) + upMass V r w W (i+1) + downMass V r w W (i+2)) ≤
        crossMass S S w := by
  let S' : Finset α := insert ⊥ (insert ⊤ S)
  have hb : ⊥ ∈ S' := Finset.mem_insert_self _ _
  have ht : ⊤ ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨K, V, hu, hbK, htK, hK⟩ := exists_heaviest S' hb ht (fun x _ => hw x)
  obtain ⟨W, _⟩ := hK.windows hbK htK hr.strict
  have hf := hK.internal hbK htK hr.strict
  refine ⟨K, V, W, hK.ordered, ?_, hK, hf, ?_, sum_levelMass hf w, ?_⟩
  · ext x
    constructor
    · intro hx
      have hn : x ∉ K := fun h => Finset.disjoint_left.mp hK.disjoint h hx
      have hs : x ∈ S' := hu ▸ Finset.mem_union_right K hx
      refine Finset.mem_sdiff.mpr ⟨?_, hn⟩
      rcases Finset.mem_insert.mp hs with h | h
      · exact (hn (h.symm ▸ hbK)).elim
      rcases Finset.mem_insert.mp h with h | h
      · exact (hn (h.symm ▸ htK)).elim
      exact h
    · intro hx
      obtain ⟨hs, hn⟩ := Finset.mem_sdiff.mp hx
      have h : x ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs)
      rw [← hu] at h
      exact (Finset.mem_union.mp h).resolve_left hn
  · intro T hs hc
    have ht' : insert ⊥ (insert ⊤ T) ⊆ K ∪ V := by
      rw [hu]
      exact Finset.insert_subset_insert ⊥ (Finset.insert_subset_insert ⊤ hs)
    have hh := hK.least_outside ht' hc.with_endpoints
    rw [hu] at hh
    refine hh.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hw x))
    intro x hx
    obtain ⟨hxs, hn⟩ := Finset.mem_sdiff.mp hx
    have hout : x ∉ T := fun h => hn (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    refine Finset.mem_sdiff.mpr ⟨?_, hout⟩
    rcases Finset.mem_insert.mp hxs with h | h
    · exact (hn (Finset.mem_insert.mpr (Or.inl h))).elim
    rcases Finset.mem_insert.mp h with h | h
    · exact (hn (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h)))).elim
    exact h
  · have h := level_energy W hr hK hf (fun x _ => hw x)
    rw [hu] at h
    exact h.trans_eq (crossMass_endpoints S w)

end SharpChain
