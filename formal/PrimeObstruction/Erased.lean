import PrimeObstruction.Alternating

/-! # Cancellation implies all integral tests -/

noncomputable section
namespace PrimeObstruction.Integral

open PrimeObstruction.Series.Word
variable {ι Q : Type*}

lemma alternating_score (l : List ι) (f : ι → ℤ) :
    score (signed true l) f = CayleyGame.alternating f l := by
  have e (b : Bool) : score (signed b l) f =
      if b then CayleyGame.alternating f l else -CayleyGame.alternating f l := by
    induction l generalizing b with
    | nil => simp [signed, score, CayleyGame.alternating]
    | cons x l ih =>
      simp only [signed, score, CayleyGame.alternating, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]
      cases b <;> simp <;> ring
  exact e true

lemma map_signed (π : ι → Q) (l : List ι) (b : Bool) (L : List (Q → ℤ)) :
    coefficient (pull π L) (signed b l) = coefficient L (signed b (l.map π)) := by
  induction l generalizing b L with
  | nil =>
    cases L <;> rfl
  | cons x l ih =>
    induction L with
    | nil => rfl
    | cons v L hv =>
      cases b
      · simp only [signed, List.map_cons, pull, coefficient_backward,
          Function.comp_apply, Bool.not_false] at hv ⊢
        rw [hv]
        exact congrArg (· - _) (ih true (v::L))
      · simp only [signed, List.map_cons, pull, coefficient_forward,
          Function.comp_apply, Bool.not_true]
        exact congrArg₂ (· + ·) (ih false (v::L)) (congrArg (v (π x) * ·) (ih false L))

lemma erased_constant {l : List ι} (h : CayleyGame.Erases Eq l) (b : Bool) :
    series (signed b l) = series [] := by
  induction h with
  | nil => rfl
  | @insert p s x y e _ ih =>
    subst y
    obtain ⟨t,ht⟩ := signed_append b p
    rw [ht, series_append, signed, signed, Bool.not_not]
    have he : series ((x,t)::(x,!t)::signed t s) = series (signed t s) := by
      simpa only [Bool.not_not] using cancel_letter x (!t) (signed t s)
    rw [he, ← series_append, ← ht, ih]

theorem erased_passes (π : ι → Q) {l : List ι} (h : CayleyGame.Erases Eq (l.map π))
    (b : Bool) (c : ℕ) : Passes ℤ c π (signed b l) := by
  intro L hn _
  rw [map_signed]
  change series _ _ = 0
  rw [erased_constant h]
  cases L with
  | nil => exact (hn rfl).elim
  | cons v L => rfl

theorem erased_through [DecidableEq Q] (π : ι → Q) {l : List ι}
    (h : CayleyGame.Erases Eq (l.map π)) (b : Bool) (c : ℕ) :
    Through ℤ c π (signed b l) := by
  intro L hn hl
  exact erased_passes _ h b c (L.map (basis ℤ))
    (by simpa using hn) (by simpa using hl)

end PrimeObstruction.Integral
