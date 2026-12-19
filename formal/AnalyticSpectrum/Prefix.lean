import AnalyticSpectrum.Entropy

/-! A weighted Kraft inequality for a finite indexed family of lists.
The reference distribution on symbols can be nonuniform. -/

noncomputable section

namespace AnalyticSpectrum

open Finset

variable {I C : Type*}

def wordMass (p : I → ℝ) (w : List I) : ℝ := (w.map p).prod

def duration (ℓ : I → ℝ) (w : List I) : ℝ := (w.map ℓ).sum

/-- An indexed prefix code has no repetitions. -/
def PrefixCode (w : C → List I) : Prop :=
  ∀ i j, (w i).IsPrefix (w j) → i = j

theorem wordMass_append (p : I → ℝ) (v w : List I) :
    wordMass p (v ++ w) = wordMass p v * wordMass p w := by
  simp [wordMass]

theorem duration_append (ℓ : I → ℝ) (v w : List I) :
    duration ℓ (v ++ w) = duration ℓ v + duration ℓ w := by
  simp [duration]

theorem wordMass_pos {p : I → ℝ} (hp : ∀ i, 0 < p i) (w : List I) :
    0 < wordMass p w := by
  induction w with
  | nil => exact zero_lt_one
  | cons i w ih => exact mul_pos (hp i) ih

theorem duration_nonneg {ℓ : I → ℝ} (hl : ∀ i, 0 < ℓ i) (w : List I) :
    0 ≤ duration ℓ w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih => exact add_nonneg (hl i).le ih

theorem duration_pos {ℓ : I → ℝ} (hl : ∀ i, 0 < ℓ i) {w : List I}
    (hw : w ≠ []) : 0 < duration ℓ w := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons i w => exact add_pos_of_pos_of_nonneg (hl i) (duration_nonneg hl w)

private theorem empty_prefix (p : I → ℝ) (s : Finset C) (w : C → List I)
    (hf : ∀ i ∈ s, ∀ j ∈ s, (w i).IsPrefix (w j) → i = j)
    (he : ∃ i ∈ s, w i = []) : ∑ i ∈ s, wordMass p (w i) = 1 := by
  classical
  obtain ⟨i, hi, hw⟩ := he
  have hs : s = {i} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨hi, fun j hj => (hf i hi j hj ?_).symm⟩
    rw [hw]
    exact List.nil_prefix
  rw [hs, sum_singleton, hw]
  rfl

variable [Fintype I] {p : I → ℝ}

/-- Split the words according to their initial symbol, and apply induction
to the tail code in each class. A class can contain the empty tail. -/
theorem prefix_mass_aux (hp : IsLaw p) (n : ℕ) (s : Finset C) (w : C → List I)
    (hf : ∀ i ∈ s, ∀ j ∈ s, (w i).IsPrefix (w j) → i = j)
    (hlen : ∀ i ∈ s, (w i).length ≤ n) :
    ∑ i ∈ s, wordMass p (w i) ≤ 1 := by
  classical
  induction n generalizing s w with
  | zero =>
    rcases s.eq_empty_or_nonempty with h|⟨i, hi⟩
    · simp [h]
    · have hi' := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hlen i hi))
      exact (empty_prefix p s w hf ⟨i, hi, hi'⟩).le
  | succ n ih =>
    by_cases he : ∃ i ∈ s, w i = []
    · exact (empty_prefix p s w hf he).le
    obtain ⟨i₀, _⟩ := hp.exists_pos
    let head (i : C) := (w i).headD i₀
    let tail (i : C) := (w i).tail
    have hdecomp (i : C) (hi : i ∈ s) : w i = head i :: tail i := by
      unfold head tail
      cases h : w i with
      | nil => exact (he ⟨i, hi, h⟩).elim
      | cons => rfl
    rw [← sum_fiberwise s head (fun i => wordMass p (w i)), ← hp.total]
    apply sum_le_sum
    intro j _
    let S := s.filter fun i => head i = j
    have step (i : C) (hi : i ∈ S) : w i = j :: tail i := by
      obtain ⟨hmem, hj⟩ := mem_filter.mp hi
      exact (hdecomp i hmem).trans (congrArg (fun k => k :: tail i) hj)
    have htail : ∀ i ∈ S, ∀ k ∈ S, (tail i).IsPrefix (tail k) → i = k := by
      intro i hi k hk h
      apply hf i (mem_filter.mp hi).1 k (mem_filter.mp hk).1
      rw [step i hi, step k hk]
      exact List.cons_prefix_cons.mpr ⟨rfl, h⟩
    have hlength : ∀ i ∈ S, (tail i).length ≤ n := by
      intro i hi
      have h := hlen i (mem_filter.mp hi).1
      rw [step i hi, List.length_cons] at h
      exact Nat.le_of_succ_le_succ h
    calc
      _ = p j * ∑ i ∈ S, wordMass p (tail i) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [step i hi]
        rfl
      _ ≤ p j * 1 := mul_le_mul_of_nonneg_left (ih S tail htail hlength) (hp.nonneg j)
      _ = p j := mul_one _

theorem prefix_mass_le [Fintype C] (hp : IsLaw p) {w : C → List I}
    (hf : PrefixCode w) : ∑ i, wordMass p (w i) ≤ 1 :=
  prefix_mass_aux hp (univ.sup fun i => (w i).length) univ w
    (fun i _ j _ => hf i j) (fun _ hi => le_sup (f := fun i => (w i).length) hi)

end AnalyticSpectrum
