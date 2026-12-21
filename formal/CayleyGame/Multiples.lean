import CayleyGame.Balance
import CayleyGame.Fold

/-! # Exact signed counts and integral second-order witnesses -/

namespace CayleyGame

open Row

variable {H : Type*} [Fintype H]

def Weight (w : List (Row H)) (k : ℤ) : Prop :=
  ∀ f : Row H → ℤ, alternating f w = k * ∑ h, (f (E h) - f (O h))

lemma Weight.append {w v : List (Row H)} {k l : ℤ} (h : Weight w k)
    (hw : Even w.length) (h' : Weight v l) : Weight (w ++ v) (k+l) := by
  intro f
  rw [alternating_append, hw.neg_one_pow, one_mul, h f, h' f, add_mul]

def basicWord (s : List H) : List (Row H) := s.flatMap fun h => [E h, O h]

omit [Fintype H] in
lemma basic_even (s : List H) : Even (basicWord s).length := by
  induction s with
  | nil => exact ⟨0, rfl⟩
  | cons x s ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    change (E x :: O x :: basicWord s).length = _
    rw [List.length_cons, List.length_cons, hn]
    omega

omit [Fintype H] in
lemma basic_value (s : List H) (f : Row H → ℤ) :
    alternating f (basicWord s) = (s.map fun h => f (E h) - f (O h)).sum := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    change alternating f (E x :: O x :: basicWord s) = _
    rw [alternating, alternating, ih, List.map_cons, List.sum_cons]
    ring

lemma natural_word (n : ℕ) : ∃ w : List (Row H), Even w.length ∧ Weight w n := by
  induction n with
  | zero => exact ⟨[], ⟨0, rfl⟩, fun f => by simp [alternating]⟩
  | succ n ih =>
    obtain ⟨w, hw, hv⟩ := ih
    let s := (Finset.univ : Finset H).toList
    have he : Weight (basicWord s) 1 := by
      intro f
      rw [basic_value, one_mul]
      exact Finset.sum_map_toList _ _
    refine ⟨w ++ basicWord s, ?_, ?_⟩
    · rw [List.length_append]
      exact hw.add (basic_even s)
    · rw [Nat.cast_succ]
      exact hv.append hw he

lemma integer_word (k : ℤ) : ∃ w : List (Row H), Even w.length ∧ Weight w k := by
  obtain ⟨w, hw, hv⟩ := natural_word (H := H) k.natAbs
  rw [Int.natCast_natAbs] at hv
  rcases le_total 0 k with hk | hk
  · rw [abs_of_nonneg hk] at hv
    exact ⟨w, hw, hv⟩
  · rw [abs_of_nonpos hk] at hv
    refine ⟨w.reverse, by simpa using hw, fun f => ?_⟩
    rw [alternating_reverse, hw.neg_one_pow, hv f]
    ring

variable [Group H]

lemma Weight.balanced {w : List (Row H)} {k : ℤ} (h : Weight w k)
    (a : H) (f : H → ℤ) : alternating f (w.map (question a)) = 0 := by
  rw [alternating_map, h, Finset.sum_sub_distrib]
  have he : ∑ x, f (x*a) = ∑ x, f x := Equiv.sum_comp (Equiv.mulRight a) f
  simp only [question, he, sub_self, mul_zero]

variable [DecidableEq H]

omit [Group H] in
lemma Weight.counts {w : List (Row H)} {k : ℤ} (h : Weight w k) : Counts w k := by
  constructor <;> intro i <;> rw [h] <;> simp [delta]

theorem twice_pass (k : ℤ) :
    ∃ w : List (Row H), Even w.length ∧ Weight w (2*k) ∧ SecondOrder w := by
  obtain ⟨w, hw, hv⟩ := integer_word (H := H) k
  refine ⟨foldWord w (E 1), fold_even _ _, fun f => ?_, ?_⟩
  · rw [alternating_fold f hw, hv, mul_assoc]
  · intro a t u htu
    have hm : (foldWord w (E 1)).map (question a) =
        foldWord (w.map (question a)) (question a (E 1)) := by simp [foldWord]
    rw [hm]
    exact mixed_fold _ _ (delta_disjoint htu) (hv.balanced a _) (hv.balanced a _) _

omit [Fintype H] in
lemma append_second {w v : List (Row H)} (hw : SecondOrder w)
    (hv : SecondOrder v) (hf : FirstOrder v) : SecondOrder (w ++ v) := by
  intro a t u htu
  rw [List.map_append, mixed_append, hw a t u htu, hv a t u htu, hf, mul_zero, add_zero, add_zero]

end CayleyGame
