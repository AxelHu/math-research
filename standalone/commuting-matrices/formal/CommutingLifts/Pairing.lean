module
public import CommutingLifts.Tile

/-!
# A checked sequence of pair deletions
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix
variable {K I : Type*} [Field K] [Fintype I] [LinearOrder I]

namespace Certificate

/-- Each instruction matches the first tile to the specified tile in
the remaining list, using a path of equality-preserving moves. -/
abbrev Script := List (Nat × List Move)

def check : Script → List Tile → Bool
  | [], ts => ts.isEmpty
  | (i,ops)::ps, t::ts =>
    decide (ts[i]? = some (ops.foldl Tile.step t)) && check ps (ts.eraseIdx i)
  | _::_, [] => false

private lemma extract_sum {T : Type*} (f : T → K)
    {ts : List T} {i : Nat} {t : T} (h : ts[i]? = some t) :
    (ts.map f).sum = f t + ((ts.eraseIdx i).map f).sum := by
  induction ts generalizing i with
  | nil => simp at h
  | cons a ts ih =>
    cases i with
    | zero =>
      have ha : a = t := by simpa using h
      simp [ha]
    | succ i =>
      rw [List.getElem?_cons_succ] at h
      rw [List.eraseIdx_cons_succ,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
          ih h,add_left_comm]

theorem sound [CharP K 2] (M : Labeling I K) (ps : Script) (ts : List Tile)
    (h : check ps ts = true) : (ts.map (Tile.orbit M)).sum = 0 := by
  induction ps generalizing ts with
  | nil => cases ts <;> simp_all [check]
  | cons pair ps ih =>
    rcases pair with ⟨i,ops⟩
    cases ts with
    | nil => simp [check] at h
    | cons t ts =>
      simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
      rw [List.map_cons,List.sum_cons,extract_sum _ h.1,Tile.orbit_steps,ih _ h.2,add_zero,
        CharTwo.add_self_eq_zero]

end Certificate

end
end CommutingLifts
