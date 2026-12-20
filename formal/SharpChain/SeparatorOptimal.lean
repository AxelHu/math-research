import SharpChain.SeparatorDelete

/-! The cut criterion on a normalized optimizer. No designated endpoints,
ambient finiteness, or closure of the support under lattice operations
are required. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} [Lattice α] {w : α → ℝ} {K S : Finset α}
    {r : α → ℕ} {M : ℝ}

/-- All one-point deletions obey the same ratio bound if a given normalized
ratio is optimal among restrictions of the finite measure. -/
theorem deletionBound_of_restrictions
    (hb : ∀ U ⊆ S, ∃ T ⊆ U, LinearSet T ∧
      (∑ y ∈ U \ T, w y)^2 ≤ M * crossMass U U w) :
    DeletionBound S w M :=
  fun x _ _ => hb (S.erase x) (Finset.erase_subset x S)

/-- At a normalized optimizer every maximum-weight chain works. The
comparison with competing weights is used only through DeletionBound. -/
theorem separator_at_minimum (hr : StrictMono r) (hw : ∀ x ∈ S, 0 < w x)
    (hm : 0 < M) (hp : crossMass S S w = M)
    (hk : K ⊆ S) (hc : LinearSet K) (he : ∑ y ∈ S \ K, w y = M)
    (hmin : ∀ T ⊆ S, LinearSet T → M ≤ ∑ y ∈ S \ T, w y)
    (hd : DeletionBound S w M) (i : ℕ)
    (hs : 1 < restWeight w (level (S \ K) r i) + restWeight w (level (S \ K) r (i+2)))
    (h : 3 * (1 - levelMass (S \ K) r w i) < restWeight w (level (S \ K) r (i+2)) ∨
         3 * (1 - levelMass (S \ K) r w (i+2)) < restWeight w (level (S \ K) r i)) :
    ∃ z, r z = i+1 ∧
      (∀ t ∈ level (S \ K) r i, t ≤ z) ∧
      (∀ t ∈ level (S \ K) r (i+2), z ≤ t) ∧
      ∀ t ∈ S, z ≤ t ∨ t ≤ z := by
  have hu : K ∪ (S \ K) = S := Finset.union_sdiff_of_subset hk
  have hK : Heaviest K (S \ K) w := by
    refine ⟨hc, Finset.disjoint_left.mpr (fun _ h1 h2 => (Finset.mem_sdiff.mp h2).2 h1), ?_⟩
    intro T ht hT
    rw [hu] at ht
    have h1 := Finset.sum_sdiff hk (f := w)
    have h2 := Finset.sum_sdiff ht (f := w)
    linarith only [h1, h2, he, hmin _ ht hT]
  have hw' : ∀ x ∈ K ∪ (S \ K), 0 ≤ w x := by
    rw [hu]
    exact fun x hx => (hw x hx).le
  have row : ∀ t ∈ K ∪ (S \ K), chainConflict (K ∪ (S \ K)) w t < 1 := by
    intro t ht
    exact hK.row_lt_one hm he (by rw [hu, hp]) hw' (by rwa [hu]) ht
      (hw t (by rwa [← hu]))
  obtain ⟨z, hz, hl, hu', hf⟩ := hK.separator hr hw' row i hs h
  rw [hu] at hf
  exact ⟨z, hz, hl, hu', hf⟩

end SharpChain
