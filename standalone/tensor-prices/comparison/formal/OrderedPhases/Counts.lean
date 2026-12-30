module

public import OrderedPhases.Stage

@[expose] public section

/-!
# Writing a zero-sum vector as a list of pairs

Pair each positive occurrence with the reference input, and reverse the
pair at a negative occurrence. This also gives a length bound for binary
alphabets, where balanced counts already force ordered cancellation.
-/

namespace OrderedPhases

variable {X J D : Type*}

def copies (x y : X) (n : ℤ) : Word X :=
  if 0 ≤ n then List.replicate n.natAbs (x,y) else List.replicate n.natAbs (y,x)

theorem copies_length (x y : X) (n : ℤ) : (copies x y n).length = n.natAbs := by
  unfold copies
  split <;> simp

variable [DecidableEq X]

theorem count_pair (x y : X) :
    count [(x,y)] = (Pi.single x 1 : X → ℤ) - Pi.single y 1 := by simp [count,signed]

theorem count_copies (x y : X) (n : ℤ) :
    count (copies x y n) = n • ((Pi.single x 1 : X → ℤ) - Pi.single y 1) := by
  unfold copies
  split
  · rename_i h
    simp only [count,signed,List.map_replicate,List.sum_replicate]
    rw [← natCast_zsmul, Int.natCast_natAbs,abs_of_nonneg h]
  rename_i h
  simp only [count,signed,List.map_replicate,List.sum_replicate]
  rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_neg (lt_of_not_ge h),neg_smul,
    ← smul_neg,neg_sub]

theorem combine (s : Finset X) (w : X → Word X) :
    ∃ v : Word X, count v = ∑ x ∈ s, count (w x) ∧ v.length = ∑ x ∈ s, (w x).length := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[],by simp [count,signed],by simp⟩
  | insert a s ha ih =>
    obtain ⟨v,hv,hl⟩ := ih
    refine ⟨w a ++ v,?_,?_⟩
    · rw [count_append,hv,Finset.sum_insert ha]
    rw [List.length_append,hl,Finset.sum_insert ha]

variable [Fintype X]

theorem reference_word (x₀ : X) (z : X → ℤ) (hz : ∑ x, z x = 0) :
    ∃ w : Word X, count w = z ∧ w.length = ∑ x, (z x).natAbs := by
  obtain ⟨w,hw,hl⟩ := combine Finset.univ (fun x => copies x x₀ (z x))
  refine ⟨w,?_,by simpa only [copies_length] using hl⟩
  simp only [count_copies,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,hz,zero_smul,
    sub_zero] at hw
  have he (x : X) : z x • (Pi.single x 1 : X → ℤ) = Pi.single x (z x) := by
    ext y
    by_cases h : y = x
    · subst y
      simp
    simp [Pi.single_eq_of_ne h]
  simp_rw [he,Finset.univ_sum_single] at hw
  exact hw

omit [DecidableEq X] in
theorem total_zero [Nonempty J] [Fintype D] [DecidableEq D] {L : J → X → D}
    {z : X → ℤ} (h : z ∈ relations L) : ∑ x, z x = 0 := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have hh := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s _ => (mem_relations L z).mp h j s)
  rw [Finset.sum_comm] at hh
  simpa using hh

end OrderedPhases
