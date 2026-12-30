module

public import CommutingLifts.NestedIdealsDifference
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Full and single-slot switches on the selected points

For words without repetitions the whole transposition is a single
test. For words with repetitions we need to switch several different
slots independently. Freezing only one slot at a time keeps the
one-step ideal improvement available for iteration.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

variable {σ : Type*}

/-- Transpose i and j only in the indicated positions. -/
def switched (i j : ι) (w : σ → ι) (T : Finset σ) (s : σ) :=
  if s ∈ T then Equiv.swap i j (w s) else w s

/-- Specialize just the selected point s to label k. -/
def freeze (s : σ) (k : ι) : Selected σ ι R →+* Selected σ ι R :=
  eval₂Hom C (fun t => if t.1 = s then C (coordinate k t.2) else X t)

theorem freeze_improves (s : σ) (i j k : ι) {h : ℕ} {P : Selected σ ι R}
    (hp : P ∈ Ideal.map C (pairIdeal i j R ^ h)) :
    freeze s k P - freeze s (Equiv.swap i j k) P ∈
      Ideal.map C (pairIdeal i j R ^ (h+1)) := by
  apply difference_step C (pairIdeal i j R) _ _ _ _ _ hp
  · exact fun _ => eval₂Hom_C _ _ _
  · exact fun _ => eval₂Hom_C _ _ _
  · intro t
    rw [freeze,freeze,eval₂Hom_X',eval₂Hom_X']
    by_cases ht : t.1 = s
    · rw [ite_eq_left ht,ite_eq_left ht,← map_sub]
      exact Ideal.mem_map_of_mem C (variable_switch i j k t.2)
    · rw [ite_eq_right ht,ite_eq_right ht,sub_self]
      exact Ideal.zero_mem _

theorem whole_switch (i j : ι) (w : σ → ι) {h : ℕ} {P : Selected σ ι R}
    (hp : P ∈ Ideal.map C (pairIdeal i j R ^ h)) :
    specialize w P - specialize (Equiv.swap i j ∘ w) P ∈ pairIdeal i j R ^ (h+1) := by
  have hx (t : σ × Bool) : (specialize w (X t) -
      specialize (Equiv.swap i j ∘ w) (X t) : XYRing ι R) ∈
        Ideal.map (RingHom.id _) (pairIdeal i j R) := by
    rw [Ideal.map_id,specialize_X,specialize_X]
    exact variable_switch _ _ _ _
  have he := difference_step (RingHom.id _) (pairIdeal i j R)
    (specialize w) (specialize (Equiv.swap i j ∘ w))
    (specialize_C w) (specialize_C _) hx hp
  rw [Ideal.map_id] at he
  exact he

theorem evaluate_freeze (w v : σ → ι) (s : σ) (k : ι)
    (hs : v s = k) (hrest : ∀ t, t ≠ s → w t = v t) (P : Selected σ ι R) :
    specialize w (freeze s k P) = specialize v P := by
  have he : (specialize w).comp (freeze s k) =
      (specialize v : Selected σ ι R →+* XYRing ι R) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,freeze,eval₂Hom_C,specialize_C,specialize_C]
    · intro t
      rw [RingHom.comp_apply,freeze,eval₂Hom_X',specialize_X v]
      by_cases ht : t.1 = s
      · rw [ite_eq_left ht,specialize_C,ht,hs]
      · rw [ite_eq_right ht,specialize_X,hrest _ ht]
  exact RingHom.congr_fun he P

end
end CommutingLifts.NestedIdeals
