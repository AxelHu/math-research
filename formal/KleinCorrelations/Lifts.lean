import KleinCorrelations.Values

/-! # From alternating counts and word length to the angular hypotheses -/

namespace KleinCorrelations

variable {X J Q : Type*} [DecidableEq X]

/-- Occurrences in odd positions minus those in even positions,
counting the first position as odd. -/
def alternating (x : X) : List X → ℤ
  | [] => 0
  | y :: w => (if y = x then 1 else 0) - alternating x w

lemma alternating_le (x : X) (w : List X) :
    (alternating x w).natAbs ≤ w.count x := by
  induction w with
  | nil => simp [alternating]
  | cons y w ih =>
    simp only [alternating, List.count_cons, beq_iff_eq]
    split <;> omega

lemma count_parity (x : X) (w : List X) : Even ((w.count x : ℤ) - alternating x w) := by
  induction w with
  | nil => simp [alternating]
  | cons y w ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n + alternating x w, ?_⟩
    simp only [alternating, List.count_cons, beq_iff_eq]
    split <;> omega

structure OrderedLift (L : J → X → Q) (r : X → ℤ) (w : List X) : Prop where
  even : Even w.length
  counts : ∀ x, alternating x w = r x
  erases : ∀ j, Erases (w.map (L j))

variable [Fintype X] {L : J → X → Q} {r : X → ℤ} {w : List X}

theorem OrderedLift.odd (h : OrderedLift L r w) (b : X → ℤ)
    (ho : Odd (∑ x, r x * b x)) : Odd (w.map b).sum := by
  rw [← sum_count]
  have he : Even (∑ x, ((w.count x : ℤ) - r x) * b x) :=
    Finset.even_sum _ (fun x _ => Even.mul_right (by rw [← h.counts]; exact count_parity x w) _)
  convert ho.add_even he using 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem OrderedLift.exactWord (h : OrderedLift L r w)
    (hl : w.length = ∑ x, (r x).natAbs) : ExactWord L r w := by
  have hle (x : X) (_ : x ∈ (Finset.univ : Finset X)) : (r x).natAbs ≤ w.count x := by
    rw [← h.counts]
    exact alternating_le x w
  have he : ∑ x, (r x).natAbs = ∑ x, w.count x := hl.symm.trans (total_count w).symm
  exact ⟨h.erases, fun x => ((Finset.sum_eq_sum_iff_of_le hle).mp he x (Finset.mem_univ _)).symm⟩

end KleinCorrelations
