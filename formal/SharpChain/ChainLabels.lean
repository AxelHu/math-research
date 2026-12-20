import SharpChain.AmbientWidth

/-! Chain labels are reused across all pieces of an ordinal sum. -/

noncomputable section
namespace SharpChain.Profile

open scoped Classical
variable {N : ℕ}

theorem ChainLabels.join {α β : Type} [Lattice α] [OrderTop α]
    [Lattice β] [OrderBot β] (hA : ChainLabels α N) (hB : ChainLabels β N) :
    ChainLabels (joined α β) N := by
  obtain ⟨f,hf,hc⟩ := hA
  obtain ⟨g,hg,hd⟩ := hB
  let label := fun z : joined α β => if z.val.2 = ⊥ then f z.val.1 else g z.val.2
  have high (z : joined α β) (hz : z.val.2 ≠ ⊥) : z.val.1 = ⊤ :=
    (show z.val.2 = ⊥ ∨ z.val.1 = ⊤ from z.property).resolve_left hz
  refine ⟨label,?_,?_⟩
  · intro z
    unfold label
    split
    · exact hf _
    exact hg _
  intro x y he
  unfold label at he
  by_cases hx : x.val.2 = ⊥
  · by_cases hy : y.val.2 = ⊥
    · rw [if_pos hx,if_pos hy] at he
      rcases hc _ _ he with h|h
      · exact Or.inl ⟨h,hx.le.trans hy.ge⟩
      exact Or.inr ⟨h,hy.le.trans hx.ge⟩
    exact Or.inl ⟨le_top.trans (high y hy).ge,hx.le.trans bot_le⟩
  by_cases hy : y.val.2 = ⊥
  · exact Or.inr ⟨le_top.trans (high x hx).ge,hy.le.trans bot_le⟩
  rw [if_neg hx,if_neg hy] at he
  rcases hd _ _ he with h|h
  · exact Or.inl ⟨le_top.trans (high y hy).ge,h⟩
  exact Or.inr ⟨le_top.trans (high x hx).ge,h⟩

variable {W : ℕ → ℕ} {d c k : ℕ} {s : ℝ}

/-- Every feasible allocation has a finite witness in an order covered
by N chains, including both endpoints and all intermediate separators. -/
theorem Allocation.realize_labels (h : Allocation W k 0 d c s) (hk : 1 ≤ k) (hN : 21 ≤ N)
    (hw : ∀ j, 1 ≤ j → j < d → 21 ≤ W j)
    (hcap : ∀ j, 1 ≤ j → j < d → W j ≤ N) :
    ∃ U : Witness W d c s, ChainLabels U.carrier N := by
  induction h with
  | empty => exact ⟨Witness.singleton W,singleton_labels W (by omega)⟩
  | @two j n s m _ hm hh ih =>
    obtain ⟨U,hu⟩ := ih (fun l hl hl' => hw l hl (by omega))
      (fun l hl hl' => hcap l hl (by omega))
    have hp : 0 < m := by omega
    have hm' := hh.trans (hcap (j+1) (by omega) (by omega))
    let V := fun i => W (j+i)
    exact ⟨U.append (Witness.antichain V m hp hh),hu.join (antichain_labels V hp hh hm')⟩
  | @three j n s _ ih =>
    obtain ⟨U,hu⟩ := ih (fun l hl hl' => hw l hl (by omega))
      (fun l hl hl' => hcap l hl (by omega))
    let V := fun i => W (j+i)
    exact ⟨U.append (Plane.witness V
      (hw (j+1) (by omega) (by omega)) (hw (j+2) (by omega) (by omega))),
      hu.join (plane_labels hN)⟩

/-- The rank-only recurrence is the special case of fully used steps. -/
theorem Tiling.full (h : Tiling W d s) (hw : ∀ j, 1 ≤ j → j < d → 1 ≤ W j) :
    ∃ c, Allocation W 1 0 d c s := by
  induction h with
  | empty => exact ⟨0,.empty⟩
  | @two j t _ ih =>
    obtain ⟨c,hc⟩ := ih fun l hl hl' => hw l hl (by omega)
    exact ⟨c+W (j+1),.two hc (hw _ (by omega) (by omega)) le_rfl⟩
  | @three j t _ ih =>
    obtain ⟨c,hc⟩ := ih fun l hl hl' => hw l hl (by omega)
    exact ⟨c+42,.three hc⟩

end SharpChain.Profile
