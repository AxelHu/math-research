import SharpChain.BudgetOverlap

/-! A small-support gap at rank three without a stability theorem. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical

section
variable {α : Type*} [PartialOrder α] [OrderBot α] [OrderTop α]
    {r : α → ℕ} {w : α → ℝ} {S U : Finset α}

/-- Any cover of the internal support by fewer than 42 points suffices.
The assumption only needs a partial order with the local rectangle restriction. -/
theorem sparse_three (hr : RectRank r) (hb : r ⊥ = 0) (hd : r ⊤ = 3)
    (hw : ∀ x, 0 ≤ w x) (hu : ∀ x ∈ S, 1 ≤ r x → r x < 3 → x ∈ U)
    (hn : U.card < 42) :
    ∃ C ⊆ S, LinearSet C ∧
      (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ C, w x ≤ ∑ x ∈ S \ T, w x) ∧
      (∑ x ∈ S \ C, w x)^2 ≤ 128/121 * crossMass S S w := by
  let S' := insert (⊥ : α) (insert ⊤ S)
  have hb' : ⊥ ∈ S' := Finset.mem_insert_self _ _
  have ht' : ⊤ ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨K,V,he,hbK,htK,hK⟩ := exists_heaviest S' hb' ht' (fun x _ => hw x)
  obtain ⟨W,_⟩ := hK.windows hbK htK hr.strict
  have hcov : CoversInterior U K V r 3 := by
    intro x hx h1 h2
    rw [he] at hx
    rcases Finset.mem_insert.mp hx with h|h
    · rw [h,hb] at h1
      omega
    rcases Finset.mem_insert.mp h with h|h
    · rw [h,hd] at h2
      omega
    exact hu _ h h1 h2
  have hl (x) : r x ≤ 3 := (hr.strict.monotone (le_top : x ≤ ⊤)).trans_eq hd
  have hp := small_pair W hK.ordered hr hcov hl (by decide : 1 ≤ 1) (by decide) hn hw
  have hf := hK.internal hbK htK hr.strict
  rw [hd] at hf
  have henergy := level_energy W hr hK hf (fun x _ => hw x)
  rw [he, show S' = insert ⊥ (insert ⊤ S) from rfl, crossMass_endpoints] at henergy
  have hsum := sum_levelMass hf w
  norm_num [Finset.sum_range_succ] at hsum henergy hp
  have hsharp : (∑ x ∈ V, w x)^2 ≤ 128/121 * crossMass S S w := by
    rw [← hsum]
    linarith only [henergy,hp,sq_nonneg (levelMass V r w 1-levelMass V r w 2)]
  obtain ⟨C,hc,hc',hmin⟩ := best_on S w
  refine ⟨C,hc,hc',hmin,?_⟩
  have hsub : S \ (S ∩ K) ⊆ V := by
    intro x hx
    obtain ⟨hx',ho⟩ := Finset.mem_sdiff.mp hx
    have hu' : x ∈ S' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx')
    rw [← he] at hu'
    exact (Finset.mem_union.mp hu').resolve_left (fun h => ho (Finset.mem_inter.mpr ⟨hx',h⟩))
  have hm := hmin (S ∩ K) Finset.inter_subset_left
    (fun _ _ hx hy => hK.ordered (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2)
  have hle := hm.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hw x))
  have h0 : 0 ≤ ∑ x ∈ S \ C, w x := Finset.sum_nonneg fun x _ => hw x
  exact (pow_le_pow_left₀ h0 hle 2).trans hsharp

end

variable {α : Type*} [Lattice α] {a b : α} {r : α → ℕ} {w : α → ℝ}
    {S : Finset α}

theorem span_three_small (hr : StrictMono r) (hab : a ≤ b)
    (hs : ∀ x ∈ S, x ∈ Set.Icc a b) (hd : r b - r a = 3)
    (hw : ∀ x, 0 ≤ w x) (hn : S.card < 42) :
    ScoreLE S w (128/121) := by
  letI : Fact (a ≤ b) := ⟨hab⟩
  letI : DecidableEq (Set.Icc a b) := fun x y => Classical.propDecidable (x=y)
  let U := S.subtype (fun t => t ∈ Set.Icc a b)
  let q := fun t : Set.Icc a b => r t.val - r a
  have hq : StrictMono q := by
    intro x y hxy
    have := hr.monotone x.property.1
    have := hr (show x.val < y.val from hxy)
    unfold q
    omega
  have hu : U.map (Function.Embedding.subtype _) = S := Finset.subtype_map_of_mem hs
  have hU : U.card < 42 := by rw [← hu, Finset.card_map] at hn; exact hn
  obtain ⟨T,ht,hc,_,hp⟩ := sparse_three (S := U) (w := fun t => w t.val)
    (RectRank.of_sup hq) (Nat.sub_self _) hd (fun t => hw t.val) (fun _ hx _ _ => hx) hU
  rw [← hu]
  apply map_score U
  refine ⟨T,ht,hc,?_⟩
  linarith only [hp,sq_nonneg ((∑ t ∈ U \ T, w t.val)-128/121)]

end SharpChain.Profile
