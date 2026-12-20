import PriorityCosts.Tail

/-! The transform of a dual equality, including one atom of slack. -/

noncomputable section
namespace PriorityCosts
open Finset

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι]

def atom (A : Finset ι) (m : ℝ) (S : Finset ι) := if A = S then m else 0

theorem alt_atom (I A : Finset ι) (m : ℝ) :
    alt I (atom A m) =
      if I ⊆ A then (-1 : ℝ)^(A.card-I.card)*m else 0 := by
  by_cases h : I ⊆ A
  · rw [if_pos h,alt,sum_eq_single (A \ I)]
    · rw [card_sdiff_of_subset h, atom, if_pos (union_sdiff_of_subset h).symm]
    · intro B hB ne
      have hd : A ≠ I ∪ B := by
        intro e
        apply ne
        rw [e]
        ext i
        have hb : i ∈ B → i ∉ I := fun hi => mem_compl.mp (mem_powerset.mp hB hi)
        simp only [mem_sdiff, mem_union]
        tauto
      rw [atom, if_neg hd, mul_zero]
    · exact fun hn => (hn (mem_powerset.mpr
        fun i hi => mem_compl.mpr (mem_sdiff.mp hi).2)).elim
  · rw [if_neg h]
    apply sum_eq_zero
    intro B _
    have he : A ≠ I ∪ B := by rintro rfl; exact h subset_union_left
    rw [atom, if_neg he, mul_zero]

theorem alt_size (I : Finset ι) (f : ℕ → ℝ) :
    alt I (fun S => f S.card) =
      ∑ k ∈ range (Iᶜ.card+1), (Iᶜ.card.choose k : ℝ)*((-1:ℝ)^k*f (I.card+k)) := by
  let g := fun k : ℕ => (-1:ℝ)^k*f (I.card+k)
  have he : alt I (fun S => f S.card) = ∑ B ∈ Iᶜ.powerset, g B.card := by
    apply sum_congr rfl
    intro B hB
    have hd : Disjoint I B := disjoint_left.mpr fun _ hi hb =>
      mem_compl.mp (mem_powerset.mp hB hb) hi
    simp only [g,card_union_of_disjoint hd]
  rw [he,sum_powerset_apply_card]
  simp only [nsmul_eq_mul,g]

variable [Fintype Ω]

def probability (p : Ω → ℝ) (T : Ω → ℕ → Finset ι) (I : Finset ι) :=
  ∑ ω, p ω * (if I = T ω I.card then 1 else 0)

def mean (p : Ω → ℝ) (n : ℕ) (b : ℝ) (d : ℕ → ℝ)
    (T : Ω → ℕ → Finset ι) (S : Finset ι) :=
  ∑ ω, p ω * score n b d (T ω) S

omit [Fintype ι] in
theorem probability_nonneg (p : Ω → ℝ) (T : Ω → ℕ → Finset ι)
    (I : Finset ι) (hp : ∀ ω, 0 ≤ p ω) : 0 ≤ probability p T I := by
  apply sum_nonneg
  intro ω _
  apply mul_nonneg (hp ω)
  split <;> norm_num

theorem extract {n : ℕ} (I : Finset ι) (hn : I.card < n) (hi : Iᶜ.Nonempty)
    (p : Ω → ℝ) (b : ℝ) (d : ℕ → ℝ) (T : Ω → ℕ → Finset ι)
    (ht : ∀ ω r, r < n → (T ω r).card = r) :
    alt I (mean p n b d T) = -d I.card * probability p T I := by
  unfold mean probability
  rw [alt_sum,mul_sum]
  apply sum_congr rfl
  intro ω _
  rw [alt_mul, isolate I hn hi b d _ (ht ω)]
  exact mul_left_comm _ _ _

end PriorityCosts
