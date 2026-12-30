import PrimeObstruction.Erased
import PrimeObstruction.Exact

/-! # Integer combinations of arbitrary order tests -/

noncomputable section
namespace PrimeObstruction.Integral

open PrimeObstruction.Series.Word

variable {ι Q I : Type*} {c : ℕ} {π : ι → Q} {w t : Signed ι}

lemma Passes.right (h : Passes ℤ c π w) (F : Coeff ι)
    (L : List (Q → ℤ)) (hl : L.length ≤ c) : prod F (series w) (pull π L) = F (pull π L) := by
  induction L generalizing F with
  | nil => change prod _ _ [] = F []; simp [prod]
  | cons a L ih =>
    have hv : series w ((a ∘ π)::pull π L) = 0 := h _ (by simp) hl
    change prod F (series w) ((a ∘ π)::pull π L) = _
    rw [prod, hv, mul_zero, zero_add, ih _ (by simp only [List.length_cons] at hl; omega)]
    rfl

lemma Passes.append (h : Passes ℤ c π w) (h' : Passes ℤ c π t) :
    Passes ℤ c π (w++t) := by
  intro L hn hl
  change series _ _ = 0
  rw [series_append, h'.right _ _ hl]
  exact h L hn hl

lemma Passes.reverse (h : Passes ℤ c π w) :
    Passes ℤ c π (PrimeObstruction.Series.Word.reverse w) := by
  intro L hn hl
  change series _ _ = 0
  rw [← h.right (series (PrimeObstruction.Series.Word.reverse w)) _ hl, ← series_append, reverse_left]
  cases L with
  | nil => exact (hn rfl).elim
  | cons => rfl

lemma score_append (w t : Signed ι) (v : ι → ℤ) :
    score (w++t) v = score w v + score t v := by simp [score]

lemma score_reverse (w : Signed ι) (v : ι → ℤ) :
    score (reverse w) v = -score w v := by
  have h := score_append (reverse w) w v
  rw [← score_linear] at h
  change series _ [v] = _ at h
  rw [reverse_left, series_empty] at h
  exact eq_neg_of_add_eq_zero_left h.symm

def multiples (c : ℕ) (A : I → ι → Q) (r : (ι → ℤ) → ℤ) : AddSubgroup ℤ where
  carrier := {k | ∃ w : Signed ι, (∀ v, score w v = k * r v) ∧ ∀ i, Passes ℤ c (A i) w}
  zero_mem' := by
    refine ⟨[], fun v => by simp [score], ?_⟩
    intro i L hn _
    cases L with
    | nil => exact (hn rfl).elim
    | cons => rfl
  add_mem' := by
    rintro k l ⟨w,hw,h⟩ ⟨t,ht,h'⟩
    refine ⟨w++t, fun v => ?_, fun i => (h i).append (h' i)⟩
    rw [score_append, hw, ht, add_mul]
  neg_mem' := by
    rintro k ⟨w,hw,h⟩
    refine ⟨reverse w, fun v => ?_, fun i => (h i).reverse⟩
    rw [score_reverse, hw, neg_mul]

lemma coprime_one (M : AddSubgroup ℤ) {a b : ℕ}
    (ha : (a : ℤ) ∈ M) (hb : (b : ℤ) ∈ M) (h : Nat.Coprime a b) : (1 : ℤ) ∈ M := by
  have e := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one, Nat.cast_one] at e
  rw [e, mul_comm (a : ℤ), mul_comm (b : ℤ)]
  exact M.add_mem (M.zsmul_mem ha _) (M.zsmul_mem hb _)

end PrimeObstruction.Integral
