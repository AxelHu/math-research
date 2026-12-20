import SharpChain.SeparatorOptimal
import SharpChain.SeparatorEnergy
import SharpChain.FiniteSupport
import SharpChain.PathForm

/-! A uniform gap in the absence of a cut. This includes the full
finite-support geometry and does not require a normalized optimizer
on the interval. -/

noncomputable section
namespace SharpChain.Separation

open scoped Classical
universe u
variable {α : Type u} [Lattice α] {S K V : Finset α}
    {r : α → ℕ} {w : α → ℝ} {d : ℕ}

/-- A separator at least two ranks from each endpoint. -/
def HasCut (S : Finset α) (r : α → ℕ) (d : ℕ) : Prop :=
  ∃ z, 2 ≤ r z ∧ r z + 2 ≤ d ∧ ∀ t ∈ S, z ≤ t ∨ t ≤ z

theorem gap_on_chain (hr : StrictMono r) (hd : 2 ≤ d)
    (hK : Heaviest K V w) (W : ∀ x ∈ V, Window K x)
    (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (hw : ∀ x, 0 ≤ w x)
    (hm : ∀ x ∈ K ∪ V, chainConflict (K ∪ V) w x < 1)
    (hc : ¬ HasCut (K ∪ V) r d) :
    ((d : ℝ)-2)/34 + (↑(d%2) : ℝ)/85 ≤
      crossMass (K ∪ V) (K ∪ V) w - 2*(∑ x ∈ V, w x) + (d:ℝ)/2 := by
  have ht : ∀ i, 1 ≤ i → i+2 < d →
      ¬ Test (levelMass V r w i) (levelPeak V r w i)
        (levelMass V r w (i+2)) (levelPeak V r w (i+2)) := by
    intro i hi hj test
    obtain ⟨z, hz, _, _, hf'⟩ := hK.separator hr (fun x _ => hw x) hm i test.1 test.2
    exact hc ⟨z, by omega, by omega, hf'⟩
  have h0 := (level_empty_ends (w := w) hf (Or.inl rfl)).1
  have h1 := (level_empty_ends (w := w) hf (Or.inr rfl)).1
  exact (path_cost (mass_nonneg hw V r) h0 h1 ht).trans
    (edge_energy hd (RectRank.of_sup hr) hK hf hw W)

variable [OrderBot α] [OrderTop α]

theorem row_endpoints (S : Finset α) (w : α → ℝ)
    (hm : ∀ x ∈ S, chainConflict S w x < 1) :
    ∀ x ∈ insert ⊥ (insert ⊤ S), chainConflict (insert ⊥ (insert ⊤ S)) w x < 1 := by
  intro x hx
  rcases Finset.mem_insert.mp hx with he|h
  · subst x
    simp [chainConflict]
  rcases Finset.mem_insert.mp h with he|hs
  · subst x
    simp [chainConflict]
  simpa [chainConflict, Finset.filter_insert] using hm x hs

/-- The deficit estimate for every finite set with row bounds.
The support need not contain either endpoint. M may be any lower
bound on the mass outside a chain. -/
theorem no_cut_score (hr : StrictMono r) (hd : 2 ≤ r ⊤)
    (hw : ∀ x, 0 ≤ w x) (hm : ∀ x ∈ S, chainConflict S w x < 1)
    (hc : ¬ HasCut S r (r ⊤)) {M : ℝ}
    (hmin : ∀ T ⊆ S, LinearSet T → M ≤ ∑ y ∈ S \ T, w y) :
    ((r ⊤ : ℝ)-2)/34 + (↑(r ⊤%2) : ℝ)/85 ≤
      crossMass S S w - 2*M + (r ⊤ : ℝ)/2 := by
  let U := insert ⊥ (insert ⊤ S)
  have hb : ⊥ ∈ U := Finset.mem_insert_self _ _
  have ht : ⊤ ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨K,V,hu,hbK,htK,hK⟩ := exists_heaviest U hb ht (fun x _ => hw x)
  obtain ⟨W, _⟩ := hK.windows hbK htK hr
  have hf := hK.internal hbK htK hr
  have hsub : S ⊆ K ∪ V := by
    rw [hu]
    exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  have hc' : ¬ HasCut (K ∪ V) r (r ⊤) := by
    rintro ⟨z,h1,h2,hc'⟩
    exact hc ⟨z,h1,h2,fun t ht => hc' t (hsub ht)⟩
  have hm' : ∀ x ∈ K ∪ V, chainConflict (K ∪ V) w x < 1 := by
    rw [hu]
    exact row_endpoints S w hm
  have H := gap_on_chain hr hd hK W hf hw hm' hc'
  rw [hu] at H
  unfold U at H
  rw [crossMass_endpoints] at H
  have hmV : M ≤ ∑ z ∈ V, w z := by
    refine (hmin (S ∩ K) Finset.inter_subset_left (fun _ _ hx hy =>
      hK.ordered (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hw y))
    intro x hx
    obtain ⟨hxs,hxk⟩ := Finset.mem_sdiff.mp hx
    exact (Finset.mem_union.mp (hsub hxs)).resolve_left
      (fun h => hxk (Finset.mem_inter.mpr ⟨hxs,h⟩))
  linarith only [H,hmV]


/-- Number of span-two blocks in the default tiling. -/
def singleCount (d : ℕ) : ℕ := d/2 - d%2

theorem score_to_gap {P M : ℝ} (hd : 4 ≤ d) (hl : d%2 = 0 ∨ 17 ≤ d)
    (h : ((d : ℝ)-2)/34 + (↑(d%2) : ℝ)/85 ≤ P - 2*M + (d:ℝ)/2) :
    (singleCount d : ℝ)/9600 < P - 2*M + Path.sharp d := by
  have he : (d:ℝ) = 2*(↑(d/2) : ℝ) + (↑(d%2) : ℝ) := by
    exact_mod_cast (show d = 2*(d/2)+d%2 by omega)
  unfold singleCount Path.sharp
  rw [Nat.cast_sub (show d%2 ≤ d/2 by omega)]
  by_cases h0 : d%2 = 0
  · have hh : (4:ℝ) ≤ d := by exact_mod_cast hd
    rw [h0,Nat.cast_zero] at he h ⊢
    linarith only [hh,he,h]
  · have hh : (17:ℝ) ≤ d := by exact_mod_cast hl.resolve_left h0
    rw [show d%2 = 1 by omega,Nat.cast_one] at he h ⊢
    linarith only [hh,he,h]

/-- All even spans at least four and all odd spans at least seventeen.
The short odd case needs a different argument. -/
theorem long_gap (hr : StrictMono r) (hd : 4 ≤ r ⊤)
    (hl : r ⊤%2 = 0 ∨ 17 ≤ r ⊤)
    (hw : ∀ x, 0 ≤ w x) (hm : ∀ x ∈ S, chainConflict S w x < 1)
    (hc : ¬ HasCut S r (r ⊤)) {M : ℝ}
    (hmin : ∀ T ⊆ S, LinearSet T → M ≤ ∑ y ∈ S \ T, w y) :
    (singleCount (r ⊤) : ℝ)/9600 <
      crossMass S S w - 2*M + Path.sharp (r ⊤) :=
  score_to_gap hd hl (no_cut_score hr (by omega) hw hm hc hmin)

end SharpChain.Separation
