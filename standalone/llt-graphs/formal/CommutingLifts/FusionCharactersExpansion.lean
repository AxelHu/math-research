module
public import CommutingLifts.FusionCharactersPayment

/-!
# Minimum forest cost recurs by a single directed shortcut
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Forest
variable {ι : Type*} [Fintype ι] {A : ι → Prop} {c : Option ι → Option ι → ℤ}
  {k : ℤ} {t : ι}

def via (c : Option ι → Option ι → ℤ) (k : ℤ) (f : ι → ι) (i : ι) : Prop :=
  c (some i) none + c none (some (f i)) - k ≤ c (some i) (some (f i))

omit [Fintype ι] in
theorem Cheapest.expand_row (h : Cheapest c k t) (f : ι → ι) (u i : ι) :
    c (some i) (lift f (via c k f) u (some i)) ≤ reduced c k i (f i) := by
  have hm := h.min (f i)
  by_cases he : via c k f i
  · simp only [lift, reduced, ite_eq_left he]
    unfold via at he
    omega
  · simp only [lift, reduced, ite_eq_right he]
    unfold via at he
    omega

theorem Cheapest.expand (h : Cheapest c k t) {f : ι → ι} (g : Good A f) :
    ∃ F, Good (more A) F ∧ bill (more A) c F ≤ k + bill A (reduced c k) f := by
  let L (u i : ι) := if A i then c (some i) (lift f (via c k f) u (some i)) else 0
  let R (i : ι) := if A i then reduced c k i (f i) else 0
  have le (u i : ι) : L u i ≤ R i := by
    unfold L R
    split_ifs
    · exact h.expand_row f u i
    · exact le_rfl
  rcases g.lift_choice (via c k f) t with done | ⟨i,ha,he,done⟩
  · refine ⟨_,done,?_⟩
    rw [split_bill]
    change c none (some t) + (∑ j, L t j) ≤ k + ∑ j, R j
    rw [h.eq]
    exact add_le_add le_rfl (sum_le_sum fun j _ => le t j)
  · refine ⟨_,done,?_⟩
    rw [split_bill]
    change c none (some (f i)) + (∑ j, L (f i) j) ≤ k + ∑ j, R j
    have a : L (f i) i ≤ R i + (k - c none (some (f i))) := by
      simp only [L,R,ha,ite_true,lift,ite_eq_left he,reduced]
      unfold via at he
      omega
    have u := credit _ _ _ _ a (fun j _ => le (f i) j)
    omega

/-- For any cost bound the two directed forest problems are equivalent. -/
theorem Cheapest.budget (h : Cheapest c k t) (A : ι → Prop) (d : ℤ) :
    (∃ F, Good (more A) F ∧ bill (more A) c F ≤ d) ↔
    ∃ f, Good A f ∧ bill A (reduced c k) f ≤ d-k := by
  constructor
  · rintro ⟨F,g,hb⟩
    obtain ⟨f,q,a⟩ := h.contract g
    exact ⟨f,q,by omega⟩
  · rintro ⟨f,q,hb⟩
    obtain ⟨F,g,a⟩ := h.expand q
    exact ⟨F,g,by omega⟩

end Forest

end FusionCharacters

end
end CommutingLifts
