import SharpChain.SeparatorProfile

/-! Uniform deficit on actual finite supports in lattice intervals. -/

noncomputable section
namespace SharpChain.Separation

open scoped Classical
universe u
variable {α : Type u} [Lattice α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} {w : α → ℝ} {S : Finset α} {M : ℝ}

/-- On a near-optimal odd interval, a cut must occur at rank two
or rank three. This is stronger than simply having some interior cut. -/
theorem early_cut (hr : StrictMono r) (hd : 5 ≤ r ⊤) (ho : r ⊤%2 = 1)
    (hw : ∀ x, 0 ≤ w x) (hm : ∀ x ∈ S, chainConflict S w x < 1)
    (hmin : ∀ T ⊆ S, LinearSet T → M ≤ ∑ y ∈ S \ T, w y)
    (hp : crossMass S S w - 2*M + Path.sharp (r ⊤) ≤ 1/1600) :
    ∃ z, (r z = 2 ∨ r z = 3) ∧ ∀ t ∈ S, z ≤ t ∨ t ≤ z := by
  let U := insert ⊥ (insert ⊤ S)
  have hb : ⊥ ∈ U := Finset.mem_insert_self _ _
  have ht : ⊤ ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨K,V,hu,hbK,htK,hK⟩ := exists_heaviest U hb ht (fun x _ => hw x)
  obtain ⟨W, _⟩ := hK.windows hbK htK hr
  have hf := hK.internal hbK htK hr
  have hsub : S ⊆ K ∪ V := by
    rw [hu]
    exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hm' : ∀ x ∈ K ∪ V, chainConflict (K ∪ V) w x < 1 := by
    rw [hu]
    exact row_endpoints S w hm
  have hmV : M ≤ ∑ z ∈ V, w z := by
    refine (hmin (S ∩ K) Finset.inter_subset_left (fun _ _ hx hy =>
      hK.ordered (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hw y))
    intro x hx
    obtain ⟨hxs,hxk⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hsub hxs)).resolve_left
      (fun h => hxk (Finset.mem_inter.mpr ⟨hxs,h⟩))
  have hcost : crossMass (K ∪ V) (K ∪ V) w - 2*(∑ x ∈ V, w x) +
      Path.sharp (r ⊤) ≤ 1/1600 := by
    rw [hu]
    unfold U
    rw [crossMass_endpoints]
    linarith only [hmV,hp]
  obtain ⟨_, H, ha⟩ := profile_model (by omega) ho hK W (RectRank.of_sup hr) hf hw hcost
  rcases H.detect hd ha with h|h
  · obtain ⟨z, hz, _, _, hz'⟩ := hK.separator hr (fun x _ => hw x) hm' 1 h.1 h.2
    exact ⟨z, Or.inl hz, fun t ht => hz' _ (hsub ht)⟩
  · obtain ⟨z, hz, _, _, hz'⟩ := hK.separator hr (fun x _ => hw x) hm' 2 h.1 h.2
    exact ⟨z, Or.inr hz, fun t ht => hz' _ (hsub ht)⟩

/-- The row bound is inherited from the original optimizer.
The interval itself need not be optimal, nor normalized to M = P. -/
theorem uniform_gap (hr : StrictMono r) (hd : 4 ≤ r ⊤)
    (hw : ∀ x, 0 ≤ w x) (hm : ∀ x ∈ S, chainConflict S w x < 1)
    (hc : ¬ HasCut S r (r ⊤))
    (hmin : ∀ T ⊆ S, LinearSet T → M ≤ ∑ y ∈ S \ T, w y) :
    (singleCount (r ⊤) : ℝ)/9600 <
      crossMass S S w - 2*M + Path.sharp (r ⊤) := by
  by_cases hl : r ⊤%2 = 0 ∨ 17 ≤ r ⊤
  · exact long_gap hr hd hl hw hm hc hmin
  have ho : r ⊤%2 = 1 := by omega
  have hn : (singleCount (r ⊤) : ℝ) ≤ 6 := by
    exact_mod_cast (show singleCount (r ⊤) ≤ 6 by unfold singleCount; omega)
  by_contra! hf
  obtain ⟨z, hz, hz'⟩ := early_cut hr (by omega) ho hw hm hmin (by linarith only [hn,hf])
  exact hc ⟨z, by omega, by omega, hz'⟩

end SharpChain.Separation
