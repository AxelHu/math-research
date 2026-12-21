import JointRank.Adapted

/-!
# Uniform choices of actual basis vectors

For a fixed subspace table a finite pool is chosen before any scales are
specified. Every flag admits an adapted basis from the pool. A vector's
width records exactly the last threshold before it enters the subspace.
-/

open Finset Module Submodule

noncomputable section

namespace JointRank

variable {K E A : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- A finite collection of test vectors spanning all the prescribed subspaces. -/
structure Pool (M : Finset A → Submodule K E) (G : Set E) : Prop where
  finite : G.Finite
  full : span K G = ⊤
  generates : ∀ J, span K (G ∩ (M J : Set E)) = M J

theorem finite_generators [FiniteDimensional K E] (U : Submodule K E) :
    ∃ G : Set E, G.Finite ∧ span K G = U := by
  have h := linearIndepOn_empty K (id : E → E)
  have hsub : (∅ : Set E) ⊆ (U : Set E) := Set.empty_subset _
  refine ⟨h.extend hsub, ?_, (h.span_extend_eq_span hsub).trans U.span_eq⟩
  exact (h.linearIndepOn_extend hsub).linearIndependent.finite

variable [Fintype A]

theorem pool_exists [FiniteDimensional K E] (M : Finset A → Submodule K E) :
    ∃ G : Set E, Pool M G := by
  classical
  choose g hg hs using (fun J => finite_generators (M J))
  obtain ⟨G, hG, htop⟩ := finite_generators (⊤ : Submodule K E)
  refine ⟨G ∪ ⋃ J, g J, hG.union (Set.finite_iUnion hg), ?_, ?_⟩
  · exact top_unique (htop.ge.trans (span_mono Set.subset_union_left))
  · intro J
    refine le_antisymm (span_le.mpr Set.inter_subset_right) ?_
    apply (hs J).ge.trans
    apply span_mono
    intro v hv
    exact ⟨Or.inr (Set.mem_iUnion.mpr ⟨J, hv⟩), span_le.mp (hs J).le hv⟩

/-- All encountered subspaces, including any repeated threshold events. -/
def flagSet (M : Finset A → Submodule K E) (u : A → ℝ) : Set (Submodule K E) :=
  Set.range (fun x => M (realRemoved u x))

theorem flagSet_chain {M : Finset A → Submodule K E} (hM : Monotone M) (u : A → ℝ) :
    IsChain (· ≤ ·) (flagSet M u) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ _
  rcases le_total x y with h | h
  · exact Or.inl (hM (realRemoved_mono u h))
  · exact Or.inr (hM (realRemoved_mono u h))

theorem Pool.choose_basis [FiniteDimensional K E] {M : Finset A → Submodule K E}
    {G : Set E} (hg : Pool M G) (hM : Monotone M) (u : A → ℝ) :
    ∃ B : Set E, B ⊆ G ∧ Adapted (flagSet M u) B := by
  refine adapted_from_pool _ (flagSet_chain hM u) G hg.full ?_
  rintro _ ⟨x, rfl⟩
  exact hg.generates _

/-- One finite pool works at once for every choice of truncation scales. -/
theorem uniform_bases [FiniteDimensional K E] {M : Finset A → Submodule K E}
    (hM : Monotone M) :
    ∃ G : Set E, G.Finite ∧ ∀ u : A → ℝ, ∃ B : Set E, B ⊆ G ∧ Adapted (flagSet M u) B := by
  obtain ⟨G, hg⟩ := pool_exists M
  exact ⟨G, hg.finite, fun u => hg.choose_basis hM u⟩

/-- Width of one of the actual vectors of a common basis. -/
def basisWidth (M : Finset A → Submodule K E) (u : A → ℝ) (L : ℝ)
    (B : Set E) (v : B) : ℝ := by
  classical
  exact width u L (fun J => (v : E) ∉ M J)

variable {M : Finset A → Submodule K E} {u : A → ℝ} {L x : ℝ} {B : Set E}

theorem basisWidth_bounds (M : Finset A → Submodule K E) (u : A → ℝ)
    (hL : 0 ≤ L) (B : Set E) (v : B) : basisWidth M u L B v ∈ Set.Icc 0 L := by
  classical
  exact width_bounds u hL _

theorem basisWidth_cases (M : Finset A → Submodule K E) (u : A → ℝ)
    (L : ℝ) (B : Set E) (v : B) :
    basisWidth M u L B v = 0 ∨ basisWidth M u L B v = L ∨
      ∃ i, basisWidth M u L B v = u i := by
  classical
  exact width_cases u L _

theorem basisWidth_spec (hM : Monotone M) (hx : x ∈ Set.Ioc 0 L) (v : B) :
    x ≤ basisWidth M u L B v ↔ (v : E) ∉ M (realRemoved u x) := by
  classical
  exact width_spec u hx _ (fun _ _ h hnot hmem => hnot (hM h hmem))

theorem basisWidth_lt (hM : Monotone M) (hx : x ∈ Set.Ioc 0 L) (v : B) :
    basisWidth M u L B v < x ↔ (v : E) ∈ M (realRemoved u x) := by
  simpa only [not_le, not_not] using not_congr (basisWidth_spec (u := u) hM hx v)

variable [Fintype B]

theorem basisWidth_inside (hM : Monotone M) (hx : x ∈ Set.Ioc 0 L) :
    realRemoved (basisWidth M u L B) x = inside B (M (realRemoved u x)) := by
  ext v
  simp only [realRemoved, mem_filter, mem_univ, true_and, mem_inside]
  exact basisWidth_lt hM hx v

theorem basisWidth_outside (hM : Monotone M) (hx : x ∈ Set.Ioc 0 L) :
    univ.filter (fun v : B => x ≤ basisWidth M u L B v) =
      outside B (M (realRemoved u x)) := by
  ext v
  simp only [mem_filter, mem_univ, true_and, mem_outside]
  exact basisWidth_spec hM hx v

theorem Adapted.realLost_eq (h : Adapted (flagSet M u) B) (hM : Monotone M)
    (hx : x ∈ Set.Ioc 0 L) :
    realLost (basisWidth M u L B) x = finrank K (M (realRemoved u x)) := by
  rw [realLost, basisWidth_inside hM hx]
  exact h.inside_card ⟨x, rfl⟩

theorem Adapted.realRemaining_eq (h : Adapted (flagSet M u) B) (hM : Monotone M)
    (hx : x ∈ Set.Ioc 0 L) :
    realRemaining (basisWidth M u L B) x + finrank K (M (realRemoved u x)) = finrank K E := by
  rw [realRemaining, basisWidth_outside hM hx]
  exact h.outside_card ⟨x, rfl⟩

end JointRank
