import CayleyGame.Character
import CayleyGame.Multiples
import CayleyGame.Sylow

/-!
# Classification of refutations and the integral second-order test

Necessity passes through an integer character. Sufficiency first
lifts a freely cancelling odd multiple using a normal complement,
then adjusts arbitrary even differences by reversing a word.
-/

namespace CayleyGame

variable {H : Type*} [Group H] [DecidableEq H]

def Passes (H : Type*) [Group H] [DecidableEq H] (k : ℤ) : Prop :=
  ∃ w : List (Row H), Even w.length ∧ Counts w k ∧ SecondOrder w

omit [Group H] in
lemma Counts.append {w v : List (Row H)} {k l : ℤ} (h : Counts w k)
    (hw : Even w.length) (h' : Counts v l) : Counts (w ++ v) (k+l) := by
  constructor
  · intro i
    rw [alternating_append, hw.neg_one_pow, one_mul, h.1, h'.1]
  · intro i
    rw [alternating_append, hw.neg_one_pow, one_mul, h.2, h'.2]
    ring

variable [Fintype H]

theorem refutation_iff (P : Sylow 2 H) :
    (∃ v : List (Row H), Refutation v) ↔ IsCyclic P := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk, hc⟩ := hw.odd_counts
    exact (systemOfWord w k hc (second_of_cancel hw.1)).cyclic_sylow hk P
  · intro h
    exact cyclic_sylow_refutation P

theorem passes_iff (P : Sylow 2 H) (k : ℤ) :
    Passes H k ↔ Even k ∨ IsCyclic P := by
  constructor
  · rintro ⟨w, _, hc, hs⟩
    by_cases hk : Even k
    · exact Or.inl hk
    exact Or.inr ((systemOfWord w k hc hs).cyclic_sylow (Int.not_even_iff_odd.mp hk) P)
  · intro h
    by_cases he : Even k
    · obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
      obtain ⟨w, hw, hv, hs⟩ := twice_pass (H := H) m
      exact ⟨w, hw, hm.symm ▸ hv.counts, hs⟩
    obtain ⟨v, hv⟩ := (refutation_iff P).mpr (h.resolve_left he)
    obtain ⟨c, hc, hn⟩ := hv.odd_counts
    have hd : Even (k-c) := (Int.not_even_iff_odd.mp he).sub_odd hc
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hd
    obtain ⟨w, hw, hw', hs⟩ := twice_pass (H := H) m
    have hv' : Even v.length := by simpa using (hv.1 1).even
    refine ⟨v ++ w, by rw [List.length_append]; exact hv'.add hw, ?_,
      append_second (second_of_cancel hv.1) hs (fun a _ => hw'.balanced a _)⟩
    have hk : c + 2*m = k := by omega
    exact hk ▸ hn.append hv' hw'.counts

theorem passes_odd_iff {k : ℤ} (hk : Odd k) :
    Passes H k ↔ ∃ v : List (Row H), Refutation v := by
  let P := Classical.choice (inferInstance : Nonempty (Sylow 2 H))
  rw [passes_iff P, refutation_iff P, or_iff_right (Int.not_even_iff_odd.mpr hk)]

end CayleyGame
