module
public import CommutingLifts.CumulantsHexagon

/-!
# Extending the assigned lexicographic prefix, including equal letters
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Stock
open Equiv Finset MvPolynomial Differences
open scoped Classical

variable {V L K : Type*} [LinearOrder V] [LinearOrder L] [CommRing K]
    (A : Stock V L) {E : V → V → Prop} {w : A.Word}
    {f : A.Word → MvPolynomial V K} {i j k : V}

omit [LinearOrder L] in
theorem twice (v : A.Word) (i j : V) : A.act (A.act v (swap i j)) (swap i j) = v := by
  rw [← A.act_mul,show swap i j * swap i j = (1 : Perm V) from swap_swap _ _,A.act_one]

theorem detects (h : i < j) (h₀ : A.act w (swap i j) < w) :
    A.read w j < A.read w i := by
  rcases lt_trichotomy (A.read w j) (A.read w i) with hl|he|hg
  · exact hl
  · have he' : A.act w (swap i j) = w := by
      apply Subtype.ext
      change toLex (A.read w ∘ swap i j) = toLex (A.read w)
      congr 1
      funext k
      simp only [Function.comp_apply,swap_apply_def]
      split_ifs <;> grind
    exact (ne_of_lt h₀ he').elim
  · have ht := A.swap_lt (w := A.act w (swap i j)) h
      (by rwa [A.read_act,A.read_act,swap_apply_left,swap_apply_right])
    rw [A.twice] at ht
    exact (lt_asymm h₀ ht).elim

def Through (E : V → V → Prop) (w : A.Word) (f : A.Word → MvPolynomial V K) :=
  ∀ i j, E i j → ∀ v, v ≤ w → A.act v (swap i j) ≤ w →
    X i - X j ∣ f v - f (A.act v (swap i j))

def Fits (E : V → V → Prop) (w : A.Word) (f : A.Word → MvPolynomial V K)
    (q : MvPolynomial V K) :=
  ∀ i j, E i j → A.read w j < A.read w i → X i - X j ∣ f (A.act w (swap i j)) - q

theorem patch [DecidableEq A.Word] (hE : Interval E) (hf : A.Lower E w f)
    {q : MvPolynomial V K} (hq : A.Fits E w f q) :
    A.Through E w (Function.update f w q) := by
  intro i j he v hv hu
  rcases hv.lt_or_eq with hl|rfl
  · rw [Function.update_of_ne hl.ne]
    rcases hu.lt_or_eq with h|h
    · rw [Function.update_of_ne h.ne]
      exact hf i j he v hl h
    · rw [h,Function.update_self]
      have heq : A.act w (swap i j) = v := by rw [← h,A.twice]
      have hq' := hq i j he (A.detects (hE.forward he) (by rwa [heq]))
      rwa [heq] at hq'
  · rw [Function.update_self]
    rcases hu.lt_or_eq with h|h
    · rw [Function.update_of_ne h.ne,← neg_sub _ q, dvd_neg]
      exact hq i j he (A.detects (hE.forward he) h)
    · rw [h,Function.update_self,sub_self]
      exact dvd_zero _

end Stock

end Cumulants

end
end CommutingLifts
