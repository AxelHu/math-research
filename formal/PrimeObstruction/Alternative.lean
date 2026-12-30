import PrimeObstruction.Bounded

/-!
# An initial bracket or a maximal shuffle

Use the smallest letter to compress a word into runs terminated by a
larger letter. The induction decreases the number of letters, but the
ordered alphabet can change.
-/

namespace PrimeObstruction.Series

universe u
variable {α : Type u} [LinearOrder α]

namespace Block

theorem pack {x y : α} (h : x < y) (u : List α) (hle : ∀ a ∈ u, x ≤ a) :
    ∃ b : Block x, ∃ v : List (Block x), flat (b::v) = u ++ [y] := by
  induction u with
  | nil => exact ⟨⟨0,y,h⟩, [], rfl⟩
  | cons a u ih =>
    obtain ⟨⟨n,b,hb⟩,v,hv⟩ := ih (fun z hz => hle z (.tail _ hz))
    rw [List.cons_append, ← hv]
    rcases (hle a List.mem_cons_self).eq_or_lt with ha | ha
    · subst a
      refine ⟨⟨n+1,b,hb⟩, v, ?_⟩
      rw [cons_flat, succ_emit, List.cons_append, cons_flat]
    · exact ⟨⟨0,a,ha⟩, _, by rw [cons_flat, zero_emit, List.singleton_append]⟩

theorem size_le {x : α} (l : List (Block x)) : l.length ≤ (flat l).length := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    rw [cons_flat, List.length_cons, List.length_append, Block.length]
    omega

theorem size_lt {x : α} (l : List (Block x)) (h : x ∈ flat l) :
    l.length < (flat l).length := by
  induction l with
  | nil => simp [flat] at h
  | cons b l ih =>
    rw [cons_flat, List.mem_append] at h
    rw [cons_flat, List.length_cons, List.length_append, Block.length]
    rcases h with hb | hl
    · have hn : 0 < b.run := by
        obtain ⟨n,y,hy⟩ := b
        cases n with
        | zero =>
          rw [zero_emit, List.mem_singleton] at hb
          exact (hy.ne hb).elim
        | succ n => exact Nat.succ_pos _
      have := size_le l
      omega
    · have := ih hl
      omega

end Block

private theorem alternative_le (n : ℕ) :
    ∀ {β : Type u} [LinearOrder β] (w : List β), w ≠ [] →
      w.length ≤ n → Leading w ∨ UpperShuffle w := by
  induction n with
  | zero =>
    intro β _ w hn hl
    exact (hn (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl))).elim
  | succ n ih =>
    intro β _ w hn hl
    obtain ⟨x,hx,hmin⟩ : ∃ x ∈ w, ∀ a ∈ w, x ≤ a := by
      have h : w.toFinset.Nonempty := ⟨w.getLast hn,
        List.mem_toFinset.mpr (List.getLast_mem hn)⟩
      exact ⟨w.toFinset.min' h, List.mem_toFinset.mp (Finset.min'_mem _ h),
        fun a ha => Finset.min'_le _ _ (List.mem_toFinset.mpr ha)⟩
    have hw : w.dropLast ++ [w.getLast hn] = w := List.dropLast_append_getLast hn
    have hle : ∀ y ∈ w.dropLast, x ≤ y := by
      intro y hy
      apply hmin
      rw [← hw]
      exact List.mem_append_left _ hy
    rcases (hmin _ (List.getLast_mem hn)).eq_or_lt with he | he
    · rw [← hw, ← he]
      by_cases hp : w.dropLast = []
      · rw [hp, List.nil_append]
        exact Or.inl (.one x)
      · exact Or.inr (min_last x hp hle)
    obtain ⟨b,v,hv⟩ := Block.pack he w.dropLast hle
    have hr := hv.trans hw
    have hlt := Block.size_lt (b::v) (hr.symm ▸ hx)
    rw [hr] at hlt
    rw [← hr]
    rcases ih (b::v) (by simp) (by omega) with hb | hb
    · exact Or.inl (Block.flat_leading hb)
    · exact Or.inr (Block.flat_upper hb)

theorem alternative {w : List α} (hw : w ≠ []) : Leading w ∨ UpperShuffle w :=
  alternative_le w.length w hw le_rfl

end PrimeObstruction.Series
