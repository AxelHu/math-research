module

public import PricePattern.Projection

/-! One two-letter array generates all histogram monomials. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




variable {A E I B ι L k : Type*} [Fintype I] [DecidableEq B]
  [DecidableEq A] [Field k]

/-- The same equality test serves in all characteristics. -/
def table (code : Option (Hist B (Fintype.card I)) ↪ A)
    (u v : k) (a : A) (_ : E) (x : I → B) : k :=
  if a = code (some (counts x)) then v else u

omit [Field k] in
theorem table_values (code : Option (Hist B (Fintype.card I)) ↪ A)
    (u v : k) (a : A) (e : E) (x : I → B) :
    table code u v a e x = u ∨ table code u v a e x = v := by
  unfold table
  split <;> simp

variable [Fintype A] [Fintype E] [Fintype ι] [DecidableEq L]
  (letter : ι → A × E → L) (sep : Function.Injective fun ae i => letter i ae)
  (code : Option (Hist B (Fintype.card I)) ↪ A) (e : E)
  {u v : k}

def part (u v : k) (h : Option (Hist B (Fintype.card I))) (x : I → B) : k :=
  slice letter (code h, e) (table code u v) x

variable [Fintype B]

include sep in
theorem difference (hne : u ≠ v) (h : Hist B (Fintype.card I)) (x : I → B) :
    (part letter code e u v (some h) x - part letter code e u v none x) / (v-u)
      = if h = counts x then 1 else 0 := by
  classical
  unfold part
  rw [slice_eq letter sep, slice_eq letter sep]
  by_cases hx : h = counts x
  · simp [table, hx, sub_ne_zero.mpr hne.symm]
  · simp [table, hx]

include sep in
theorem synthesis (hne : u ≠ v) (a : B → k) (x : I → B) :
    ∑ h : Hist B (Fintype.card I),
      (monomial a h / (v-u) * part letter code e u v (some h) x +
       (-(monomial a h / (v-u))) * part letter code e u v none x) =
      ∏ i, a (x i) := by
  classical
  calc
    _ = ∑ h : Hist B (Fintype.card I),
        (if h = counts x then monomial a h else 0) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, div_mul_eq_mul_div,
          mul_div_assoc, difference letter sep code e hne]
      split <;> simp
    _ = _ := by simp [monomial_counts]

end Pattern
end PhasePrices
