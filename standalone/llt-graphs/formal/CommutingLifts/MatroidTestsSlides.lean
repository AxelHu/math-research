module
public import CommutingLifts.MatroidTestsTranslate
public import CommutingLifts.MatroidTestsCyclic
public import CommutingLifts.MatroidTestsFull

/-!
# A fixed two-letter specialization forces all edge slides
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MatroidTests

open Finset Module Cumulants
open scoped Classical

open Restrictions Bag

namespace Rooks

variable {s : ℕ} (o : OrderCode s) (f : Bag s → ℤ) (m : Bag s)
    {a b c : Clr s}

theorem ordered_slide (h : EqualAt o (s+1) (fun n => f (m+n))) (h₀ : clockwise o a b c) :
    slide f s(a,c) s(a,b) s(b,c) m = 0 := by
  obtain ⟨R,hi,ht,rfl,rfl,rfl⟩ := realize o a b c h₀
  have he := h _ (R.full o) (R.full_card hi).le
  rw [complete_test, complete_test, add_comm (1 : ℤ) 2] at he
  have hd := R.triple o ht f m 2 1
  have hc := mul_left_cancel₀ (by positivity : ((2 : ℤ)+1)^Fintype.card R.Missing ≠ 0) he
  rw [hc, sub_self] at hd
  linarith

theorem force (h : EqualAt o (s+1) (fun n => f (m+n)))
    (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c) :
    slide f s(a,c) s(a,b) s(b,c) m = 0 := by
  rcases orientation o ha hb hc with h₀|h₀
  · exact ordered_slide o f m h h₀
  have he := ordered_slide o f m h h₀
  rw [Sym2.eq_swap (a := c) (b := a), Sym2.eq_swap (a := c) (b := b),
    Sym2.eq_swap (a := b) (b := a), slide, add_comm (one s(b,c)) (one s(a,c)),
    add_comm (one s(a,c)) (one s(a,b))] at he
  unfold slide
  linarith

/-- It suffices to compare the single pair of numerical values at
(2,1) and (1,2). Both the component order and the shift are fixed. -/
theorem finite_slide {I : Type*} (U : Finset I) (tag : I → Edge s)
    (ht : ∀ i ∈ U, tag i ∈ edges ⊤)
    (h : EqualAt o (s+1+2*U.card) f) (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c) :
    slide f s(a,c) s(a,b) s(b,c) (∑ i ∈ U, one (tag i)) = 0 :=
  force o f _ (shift o U tag ht f h) ha hb hc

theorem all_slides (h : ∀ k, EqualAt o k f) (hm : used m ⊆ edges ⊤)
    (ha : a ≠ b) (hb : b ≠ c) (hc : a ≠ c) :
    slide f s(a,c) s(a,b) s(b,c) m = 0 := by
  have ht (i : Numbered m) (_ : i ∈ univ) : i.1 ∈ edges ⊤ := hm (Nat.zero_lt_of_lt i.2.isLt)
  have he := finite_slide o f univ Sigma.fst ht (h _) ha hb hc
  rw [← hist, hist_fst] at he
  exact he

end Rooks

end MatroidTests

end
end CommutingLifts
