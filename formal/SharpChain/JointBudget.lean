import SharpChain.AllocationRecursion

/-! The bound with simultaneous, unequal rank capacities and total
support budget. Both a best numerical allocation and an actual closest
chain are returned. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {α : Type*} [Lattice α] [OrderBot α] [OrderTop α]
    {S : Finset α} {r : α → ℕ} {w : α → ℝ} {W : ℕ → ℕ}
    {k q n : ℕ} {D : ℝ}

theorem allocation_score (H : Settings k q) (hr : StrictMono r)
    (hb : r ⊥ = 0) (hd : 2 ≤ r ⊤) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ i, 1 ≤ i → i < r ⊤ → k ≤ W i)
    (hl : ∀ i, 1 ≤ i → i < r ⊤ → (positiveLevel S r w i).card ≤ W i)
    (hn : baseCost q (r ⊤) ≤ n) (hs : (internalSupport S w).card ≤ n)
    (hD : IsGreatest (feasible W k (r ⊤) n) D) : ScoreLE S w D := by
  apply extend_internal hw
  apply prune hw
  intro U hu hm
  have hu' : U.card ≤ n := (Finset.card_le_card hu).trans hs
  have hlev (i) (hi : r ⊥ < i) (hi' : i < r ⊤) : (level U r i).card ≤ W i := by
    refine le_trans ?_ (hl i (by omega) hi')
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx',he⟩ := mem_level.mp hx
    obtain ⟨hs',_,_,hw'⟩ := Finset.mem_filter.mp (hu hx')
    exact Finset.mem_filter.mpr ⟨mem_level.mpr ⟨hs',he⟩,hw'⟩
  have ha := allocation_interval (a := ⊥) (b := ⊤) H hr hw (r ⊤) hd bot_le (by omega)
    (fun _ _ => ⟨bot_le,le_top⟩) (fun i hi hi' => hW i (by omega) hi') hlev hm
  rw [hb] at ha
  exact ha.bound H hn hu' hD

/-- W is indexed relative to the bottom. No capacity or positivity
conditions are imposed on W outside the internal ranks. -/
theorem joint_budget (H : Settings k q) (hr : StrictMono r)
    (hd : 2 ≤ r ⊤ - r ⊥) (hw : ∀ x, 0 ≤ w x)
    (hW : ∀ i, 1 ≤ i → i < r ⊤-r ⊥ → k ≤ W i)
    (hl : ∀ i, 1 ≤ i → i < r ⊤-r ⊥ →
      (positiveLevel S r w (r ⊥+i)).card ≤ W i)
    (hn : baseCost q (r ⊤-r ⊥) ≤ n) (hs : (internalSupport S w).card ≤ n) :
    ∃ D, IsGreatest (feasible W k (r ⊤-r ⊥) n) D ∧ 0 < D ∧
      ∃ K ⊆ S, LinearSet K ∧
        (∀ T ⊆ S, LinearSet T → ∑ x ∈ S \ K, w x ≤ ∑ x ∈ S \ T, w x) ∧
        (∑ x ∈ S \ K, w x)^2 ≤ D * crossMass S S w := by
  let u := fun x => r x - r ⊥
  have hu : StrictMono u := by
    intro x y hxy
    have hx := hr.monotone (bot_le : (⊥ : α) ≤ x)
    have := hr hxy
    unfold u
    omega
  obtain ⟨D,hD,hpos⟩ := allocation_maximum H hd hW hn
  refine ⟨D,hD,hpos,score_to_distance hpos hw ?_⟩
  intro t ht
  refine allocation_score H hu (Nat.sub_self _) hd (fun x => mul_nonneg ht.le (hw x))
    hW ?_ hn ?_ hD
  · intro i hi hi'
    rw [scale_positive ht]
    have he : positiveLevel S u w i = positiveLevel S r w (r ⊥+i) := by
      ext x
      have hx := hr.monotone (bot_le : (⊥ : α) ≤ x)
      have eq : u x = i ↔ r x = r ⊥+i := by unfold u; omega
      simp only [positiveLevel, Finset.mem_filter, mem_level, eq]
    rw [he]
    exact hl i hi hi'
  rwa [internal_scale ht]

end SharpChain.Profile
