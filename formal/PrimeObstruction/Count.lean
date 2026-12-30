import PrimeObstruction.Word

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

lemma quasi_short (s t : Tests ι) (H : Coeff ι)
    (h : ∀ L, L.length ≤ s.length + t.length → H L = 0) :
    quasi H s t = 0 := by
  induction s generalizing t H with
  | nil => rw [quasi]; exact h _ (by simp)
  | cons a s ih =>
    induction t generalizing H with
    | nil => rw [quasi]; exact h _ (by simp)
    | cons b t ht =>
      rw [quasi, ih, ht, ih]
      · simp
      all_goals
        intro L hl
        apply h
        simp only [List.length_cons] at hl ⊢
        omega

variable [DecidableEq ι]

def delta (u : List ι) : Tests ι := u.map (basis ℤ)

@[simp] lemma delta_nil : delta ([] : List ι) = [] := rfl
@[simp] lemma delta_cons (a : ι) (u : List ι) :
    delta (a::u) = basis ℤ a :: delta u := rfl
@[simp] lemma length_delta (u : List ι) : (delta u).length = u.length :=
  List.length_map _

/-- In top degree only ordinary shuffles remain. If all their nonzero
    values agree, any one of them witnesses a positive multiplicity. -/
lemma count (u v : List ι) (H : Coeff ι) (b : ℤ)
    (hl : ∀ L, L.length < u.length + v.length → H L = 0)
    (hz : ∀ z, Shuffle u v z → H (delta z) ≠ 0 → H (delta z) = b) :
    ∃ m : ℕ, quasi H (delta u) (delta v) = m * b ∧
      ∀ z, Shuffle u v z → H (delta z) ≠ 0 → 0 < m := by
  induction u generalizing v H with
  | nil =>
    rw [delta_nil, quasi]
    by_cases he : H (delta v) = 0
    · refine ⟨0, by simp [he], fun z h hn => ?_⟩
      rw [h.symm.of_empty] at hn
      exact (hn he).elim
    · exact ⟨1, by simpa using hz _ (Shuffle.empty _).symm he, by simp⟩
  | cons x u ih =>
    induction v generalizing H with
    | nil =>
      rw [delta_nil, delta_cons, quasi, ← delta_cons]
      by_cases he : H (delta (x::u)) = 0
      · refine ⟨0, by rw [he]; simp, fun z h hn => ?_⟩
        rw [h.of_empty] at hn
        exact (hn he).elim
      · exact ⟨1, by simpa using hz _ (Shuffle.empty _) he, by simp⟩
    | cons y v hv =>
      have hs (L : Tests ι) (hl' : L.length ≤ u.length + v.length) (a : ι → ℤ) :
          H (a :: L) = 0 := by
        apply hl
        simp only [List.length_cons]
        omega
      obtain ⟨m, hm, pm⟩ := ih (y::v) (fun l => H (basis ℤ x :: l))
        (fun L h => hs L (by simp only [List.length_cons] at h; omega) _)
        (fun z h => hz _ (.left x h))
      obtain ⟨n, hn, pn⟩ := hv (fun l => H (basis ℤ y :: l))
        (fun L h => hs L (by simp only [List.length_cons] at h; omega) _)
        (fun z h => hz _ (.right y h))
      refine ⟨m+n, ?_, ?_⟩
      · rw [delta_cons, delta_cons, quasi, ← delta_cons, ← delta_cons,
          hm, hn, quasi_short]
        · push_cast
          ring
        · intro L h
          exact hs L (by simpa using h) _
      · intro z h e
        cases h with
        | left _ h => exact Nat.add_pos_left (pm _ h e) _
        | right _ h => exact Nat.add_pos_right _ (pn _ h e)

end PrimeObstruction.Series.Word
