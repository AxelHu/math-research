import PrimeObstruction.Blocks

/-!
# Grouping a shuffle into complete blocks

A letter from a second block that slips ahead of the first terminal
letter is a copy of the minimum. It can only lower lexicographic order.
-/

namespace PrimeObstruction.Series.Block

universe u
variable {α : Type u} [LinearOrder α] {x : α}

def Bounded (u v : List (Block x)) (w : List α) : Prop :=
  ∃ z, Shuffle u v z ∧ w ≤ flat z

theorem Bounded.symm {u v : List (Block x)} {w : List α}
    (h : Bounded u v w) : Bounded v u w := by
  obtain ⟨z, hz, hl⟩ := h
  exact ⟨z, hz.symm, hl⟩

theorem bound_left {u v : List (Block x)} {w s : List α} {a : α}
    (he : flat u = a :: s) (h : Shuffle s (flat v) w)
    (ih : ∀ r t : List (Block x), Shuffle (flat r) (flat t) w → Bounded r t w) :
    Bounded u v (a :: w) := by
  cases u with
  | nil => simp [flat] at he
  | cons b u =>
    obtain ⟨n,b,hb⟩ := b
    rw [cons_flat] at he
    cases n with
    | zero =>
      rw [zero_emit, List.singleton_append] at he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨z, hz, hle⟩ := ih u v h
      refine ⟨_, .left _ hz, ?_⟩
      rw [cons_flat, zero_emit, List.singleton_append]
      exact List.cons_le_cons _ hle
    | succ n =>
      rw [succ_emit, List.cons_append] at he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨z, hz, hle⟩ := ih (⟨n,b,hb⟩::u) v (by rwa [cons_flat])
      cases hz with
      | @left _ _ z _ hz =>
        refine ⟨_, .left _ hz, ?_⟩
        rw [cons_flat, succ_emit, List.cons_append]
        exact List.cons_le_cons _ hle
      | @right _ v z c _ =>
        refine ⟨(c::v) ++ (⟨n+1,b,hb⟩::u), (Shuffle.concat _ _).symm, ?_⟩
        rw [List.cons_append, cons_flat]
        rw [cons_flat] at hle
        exact (List.cons_le_cons _ hle).trans (extra_min c _ _).le

theorem bound {w : List α} {u v : List (Block x)}
    (hw : Shuffle (flat u) (flat v) w) : Bounded u v w := by
  induction w generalizing u v with
  | nil =>
    refine ⟨_, Shuffle.concat u v, ?_⟩
    cases flat (u ++ v) with
    | nil => exact le_rfl
    | cons a l => exact le_of_lt List.Lex.nil
  | cons a w ih =>
    generalize he : flat u = s at hw
    generalize hf : flat v = t at hw
    cases hw with
    | left _ h =>
      subst t
      exact bound_left he h @ih
    | right _ h =>
      subst s
      exact (bound_left hf h.symm @ih).symm

theorem flat_upper {w : List (Block x)} (h : UpperShuffle w) :
    UpperShuffle (flat w) := by
  obtain ⟨u,v,hu,hv,hsh,hm⟩ := h
  refine ⟨flat u, flat v, flat_ne_nil hu, flat_ne_nil hv, hsh.flat emit, ?_⟩
  intro z hz
  obtain ⟨l,hl,hle⟩ := bound hz
  apply hle.trans
  rcases (hm l hl).eq_or_lt with he|hlt
  · exact le_of_eq (congrArg flat he)
  · exact (flat_strict hlt).le

end PrimeObstruction.Series.Block
