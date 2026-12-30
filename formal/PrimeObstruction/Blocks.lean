import PrimeObstruction.Shuffle

/-! # Bracketing the shortest runs before a larger letter -/

namespace PrimeObstruction.Series
universe u

variable {α : Type u} [LinearOrder α] {x : α}

structure Block (x : α) where
  run : ℕ
  last : α
  hlt : x < last

namespace Block

def emit (b : Block x) : List α := List.replicate b.run x ++ [b.last]

theorem zero_emit {a : α} (ha : x < a) : emit (⟨0, a, ha⟩ : Block x) = [a] := rfl

theorem succ_emit {a : α} (ha : x < a) (n : ℕ) :
    emit (⟨n+1, a, ha⟩ : Block x) = x :: emit (⟨n, a, ha⟩ : Block x) := by
  simp only [emit, List.replicate_succ, List.cons_append]

theorem length (b : Block x) : b.emit.length = b.run + 1 := by simp [emit]

theorem nonempty (b : Block x) : b.emit ≠ [] := by simp [emit]

theorem injective : Function.Injective (emit (x := x)) := by
  rintro ⟨n,a,ha⟩ ⟨m,b,hb⟩ he
  have h := congrArg List.length he
  simp only [Block.length, Nat.add_right_cancel_iff] at h
  subst m
  simp [emit] at he
  subst b
  rfl

instance : LinearOrder (Block x) := LinearOrder.lift' emit injective

/-- No complete block is a proper prefix of another block. -/
theorem emit_lt {a b : Block x} (hab : a < b) (s t : List α) :
    a.emit ++ s < b.emit ++ t := by
  change a.emit < b.emit at hab
  obtain ⟨n,a,ha⟩ := a
  obtain ⟨m,b,hb⟩ := b
  induction n generalizing m with
  | zero =>
    cases m with
    | zero =>
      rw [zero_emit, zero_emit] at hab ⊢
      exact List.cons_lt_cons_iff.mpr (.inl (by simpa only [List.cons_lt_cons_iff, lt_self_iff_false, and_false, or_false] using hab))
    | succ m =>
      rw [zero_emit, succ_emit, List.cons_lt_cons_iff] at hab
      exact ((not_le.mpr ha) (hab.elim le_of_lt (fun h => h.1.le))).elim
  | succ n ih =>
    cases m with
    | zero =>
      rw [succ_emit, zero_emit]
      exact List.cons_lt_cons_iff.mpr (.inl hb)
    | succ m =>
      rw [succ_emit, succ_emit, List.cons_lt_cons_iff] at hab
      rw [succ_emit, succ_emit]
      exact cons_strict _ (ih _ (hab.resolve_left (lt_irrefl _)).2)

theorem extra_min (a : Block x) (s t : List α) :
    x :: (a.emit ++ s) < a.emit ++ t := by
  obtain ⟨n,a,h⟩ := a
  induction n with
  | zero =>
    rw [zero_emit]
    exact List.cons_lt_cons_iff.mpr (.inl h)
  | succ n ih =>
    rw [succ_emit]
    exact cons_strict _ ih

theorem leading (a : Block x) : Leading a.emit := by
  obtain ⟨n,a,h⟩ := a
  induction n with
  | zero => exact .one _
  | succ n ih =>
    rw [succ_emit]
    have hh := extra_min (⟨n,a,h⟩ : Block x) [] [x]
    rw [List.append_nil] at hh
    exact .bracket (.one x) ih hh

abbrev flat (l : List (Block x)) : List α := l.flatMap emit

theorem cons_flat (b : Block x) (l : List (Block x)) :
    flat (b::l) = b.emit ++ flat l := List.flatMap_cons

theorem flat_ne_nil {l : List (Block x)} (h : l ≠ []) : flat l ≠ [] := by
  cases l with
  | nil => contradiction
  | cons b l => simp [b.nonempty]

theorem flat_strict {l t : List (Block x)} (h : l < t) : flat l < flat t := by
  induction l generalizing t with
  | nil =>
    have ht : t ≠ [] := by
      rintro rfl
      exact lt_irrefl _ h
    have hn := flat_ne_nil ht
    change [] < flat t
    cases hs : flat t with
    | nil => exact (hn hs).elim
    | cons b l => exact List.Lex.nil
  | cons a l ih =>
    cases t with
    | nil => simp at h
    | cons b t =>
      rw [cons_flat, cons_flat]
      rcases List.cons_lt_cons_iff.mp h with hab | ⟨rfl,hlt⟩
      · exact emit_lt hab _ _
      · exact prepend_strict _ (ih hlt)

theorem flat_leading {l : List (Block x)} (h : Leading l) : Leading (flat l) := by
  induction h with
  | one b => simpa [flat] using b.leading
  | bracket _ _ h ih iu =>
    have h' := flat_strict h
    simp only [flat, List.flatMap_append] at h' ⊢
    exact .bracket ih iu h'

end Block
end PrimeObstruction.Series
