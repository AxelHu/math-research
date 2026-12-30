import PrimeObstruction.Count

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

variable [LinearOrder ι] {c : ℕ} {F G : Coeff ι}

/-- The first differing coefficient of two characters admits a
    bracketed commutator whose initial monomial has coefficient one. -/
theorem first {w : List ι} (hF : Character c F) (hG : Character c G)
    (hn : w ≠ []) (hd : w.length ≤ c)
    (hl : ∀ L, L.length < w.length → F L = G L)
    (hm : ∀ z : List ι, z.length = w.length → z < w → F (delta z) = G (delta z))
    (hw : F (delta w) ≠ G (delta w)) : Leading w := by
  rcases alternative hn with h | ⟨u,v,hu,hv,h,hmx⟩
  · exact h
  have hu' := List.length_pos_of_ne_nil hu
  have hv' := List.length_pos_of_ne_nil hv
  have he := h.length
  let H : Coeff ι := fun L => F L + (-1) * G L
  have hz (L : Tests ι) : H L = 0 ↔ F L = G L := by
    simp only [H, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero]
  have hne : H (delta w) ≠ 0 := mt (hz _).mp hw
  obtain ⟨m,hm',hpos⟩ := count u v H (H (delta w))
    (fun L hL => (hz L).mpr (hl L (by omega))) (by
      intro z hz' hne'
      rcases (hmx z hz').eq_or_lt with e | lt
      · rw [e]
      · exact (hne' ((hz _).mpr (hm z (hz'.length.trans he.symm) lt))).elim)
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (hpos _ h hne).ne'
  have hs : (delta u).length + (delta v).length ≤ c := by simpa [he] using hd
  have hh : quasi H (delta u) (delta v) = 0 := by
    unfold H
    rw [quasi_linear, hF.product _ _ hs, hG.product _ _ hs,
      hl (delta u) (by rw [length_delta]; omega),
      hl (delta v) (by rw [length_delta]; omega)]
    ring
  exact (mul_ne_zero hm0 hne (hm'.symm.trans hh)).elim

omit [LinearOrder ι] in
lemma expand_agree [Fintype ι] [DecidableEq ι] {k : ℕ}
    (hF : Character c F) (hG : Character c G)
    (hk : k ≤ c) (h : ∀ w : List ι, w.length = k → F (delta w) = G (delta w))
    (L : Tests ι) (hL : L.length = k) : F L = G L := by
  have aux (t : Tests ι) (s : List ι) (he : s.length + t.length = k) :
      F (delta s ++ t) = G (delta s ++ t) := by
    induction t generalizing s with
    | nil => simpa using h s (by simpa using he)
    | cons a t ih =>
      have hb : (delta s).length + t.length + 1 ≤ c := by
        rw [length_delta]
        simp only [List.length_cons] at he
        omega
      rw [hF.expand _ _ _ hb, hG.expand _ _ _ hb]
      refine sum_congr rfl (fun i _ => congrArg (a i * ·) ?_)
      have e := ih (s++[i]) (by simp only [List.length_cons, List.length_append,
        List.length_nil] at he ⊢; omega)
      simpa only [delta, basis, List.map_append, List.map_cons, List.map_nil,
        List.append_assoc, List.cons_append, List.nil_append] using e
  exact aux L [] (by simp [hL])

end PrimeObstruction.Series.Word
