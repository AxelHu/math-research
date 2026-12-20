import FiniteHeightGrids.Encode

/-!
Empty rows may occur in a limit. Removing them gives a genuine finite
model with the same objective and a cost bounded by the same number.
-/

noncomputable section
namespace FiniteHeightGrids
open scoped Classical

variable {R I : Type*} [Fintype R] [Fintype I] {a : R → I → ℝ}
variable {p q : ℝ} {w : I → ℝ}

def live (a : R → I → ℝ) (r : R) := ∃ i, 0 < a r i

def trim (a : R → I → ℝ) (u : Subtype (live a)) := a u.val

omit [Fintype R] [Fintype I] in
theorem dead_zero (ha : ∀ r i, 0 ≤ a r i) {r : R} (hr : ¬live a r) (i : I) :
    a r i = 0 := le_antisymm (le_of_not_gt (fun h => hr ⟨i,h⟩)) (ha r i)

omit [Fintype I] in
theorem sum_live (a : R → I → ℝ) (f : R → ℝ) (hf : ∀ r, ¬live a r → f r = 0) :
    ∑ u : Subtype (live a), f u.val = ∑ r, f r := by
  have hh := Fintype.sum_subtype_add_sum_subtype (live a) f
  have hz : ∑ u : {r // ¬live a r}, f u.val = 0 :=
    Finset.sum_eq_zero fun u _ => hf u.val u.property
  rw [hz,add_zero] at hh
  exact hh

theorem trim_objective (hp : 1 < p) (ha : ∀ r i, 0 ≤ a r i) (w : I → ℝ) :
    objective p w (trim a) = objective p w a := by
  refine sum_live a (fun r => root p w (a r)) ?_
  intro r hr
  have hp0 := (zero_lt_one.trans hp).ne'
  simp [root,moment,dead_zero ha hr,Real.zero_rpow hp0,Real.zero_rpow (inv_ne_zero hp0)]

theorem trim_nonempty (hp : 1 < p) (ha : ∀ r i, 0 ≤ a r i)
    (ho : 0 < objective p w a) : Nonempty (Subtype (live a)) := by
  rw [← trim_objective hp ha w] at ho
  by_contra! he
  letI : IsEmpty (Subtype (live a)) := he
  simp [objective] at ho

theorem trim_bound [DecidableEq I] [Nonempty I] (ha : ∀ r i, 0 ≤ a r i)
    (hc : bounded q 1 a) : bounded q 1 (trim a) := by
  intro s
  let t (r : R) := if hr : live a r then s ⟨r,hr⟩ else Classical.arbitrary I
  have he : assign (trim a) s = assign a t := by
    ext i
    have hz : ∀ r, ¬live a r → take a t r i = 0 := by
      intro r hr
      simp [take,dead_zero ha hr]
    rw [assign,assign,← sum_live a _ hz]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp [take,trim,t,u.property]
  rw [he]
  exact hc t

end FiniteHeightGrids
