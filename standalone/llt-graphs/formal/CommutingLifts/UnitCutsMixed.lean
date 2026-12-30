module
public import CommutingLifts.UnitCutsGrid
public import Mathlib.Tactic.Abel

/-!
# Elimination of the through relation including the missing rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace UnitCuts

open Finset
open scoped Classical

namespace Grid

variable {M : Type*} [AddCommGroup M] {a c r x y m k : ℕ} {L R : M →+ M} {z : M}

lemma same_iter (h : Function.Commute L R) (hz : L z = R z) (n : ℕ) :
    L^[n] z = R^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, hz, (h.iterate_left n) z, ih,
      Function.iterate_succ_apply']

/-- Entry of the second divided difference multiplied by t^m.
An exponent m+i in t and j in u leaves order r-2-i-j on the middle slot. -/
def mixed (a c r m : ℕ) (L : M →+ M) (z : M) : Table a c M :=
  fun p q =>
    let i := a-1-p.val-m
    let j := c-1-q.val
    if m ≤ a-1-p.val ∧ i+j+2 ≤ r then L^[r-2-i-j] z else 0

theorem formula (h : Function.Commute L R) (hz : L z = R z)
    (ha : a+x = r) (hc : c+y = r) (hk : k+x+y = r) (hm : k ≤ m)
    (p : Fin a) (q : Fin c) :
    mixed a c r m L z p q =
      if p.val+m < a then full a c L R (L^[m-k] z) p q else 0 := by
  have hp := p.isLt
  have hq := q.isLt
  by_cases e : p.val+m < a
  · have s : m ≤ a-1-p.val ∧ (a-1-p.val-m)+(c-1-q.val)+2 ≤ r := by omega
    have d : r-2-(a-1-p.val-m)-(c-1-q.val) = p.val+(m-k+q.val) := by omega
    simp only [mixed, ite_eq_left s, ite_eq_left e, d, full, Function.iterate_add_apply]
    rw [same_iter h hz q.val, (h.iterate_iterate (m-k) q.val) z]
  · have ne : ¬m ≤ a-1-p.val := by omega
    simp [mixed, ne, e]

theorem omitted (h : Function.Commute L R) (hz : L z = R z)
    (ha : a+x = r) (hc : c+y = r) (hk : k+x+y = r) (hm : k ≤ m) :
    Cols y R (full a c L R (L^[m-k] z) - mixed a c r m L z) := by
  intro p
  by_cases cut : p.val + m < a
  · refine ⟨0, fun q => ?_⟩
    simp [formula h hz ha hc hk hm, cut]
  · refine ⟨R^[p.val+(m-k)-y] z, fun q => ?_⟩
    simp only [Pi.sub_apply, formula h hz ha hc hk hm, ite_eq_right cut, sub_zero, full]
    rw [(h.iterate_iterate p.val q.val) (L^[m-k] z),
        ← Function.iterate_add_apply, same_iter h hz,
        ← Function.iterate_add_apply (m := y), Nat.add_sub_cancel' (show y ≤ p.val+(m-k) by omega)]

lemma col_add {F G : Table a c M} (f : Cols y R F) (g : Cols y R G) :
    Cols y R (F + G) := by
  intro p
  obtain ⟨v,hv⟩ := f p
  obtain ⟨w,hw⟩ := g p
  refine ⟨v+w, fun q => ?_⟩
  simp [hv, hw]

lemma col_sub {F G : Table a c M} (f : Cols y R F) (g : Cols y R G) :
    Cols y R (F - G) := by
  intro p
  obtain ⟨v,hv⟩ := f p
  obtain ⟨w,hw⟩ := g p
  refine ⟨v-w, fun q => ?_⟩
  simp [hv, hw]

theorem reduce [NeZero a] [NeZero c] (h : Function.Commute L R) (hz : L z = R z)
    (ha : a+x = r) (hc : c+y = r) (hk : k+x+y = r) (hm : k ≤ m) :
    InSum x y L R (mixed a c r m L z) ↔
      ∃ v w, L^[m-k] z = L^[x] v + R^[y] w := by
  rw [← top (a := a) (c := c) h]
  have o := omitted h hz ha hc hk hm
  constructor
  · rintro ⟨F,G,f,g,e⟩
    refine ⟨F,_,f,col_add g o,?_⟩
    rw [e]
    abel
  · rintro ⟨F,G,f,g,e⟩
    refine ⟨F,_,f,col_sub g o,?_⟩
    rw [e]
    abel

end Grid

end UnitCuts

end
end CommutingLifts
