import DependentRotations.WordMarginal
import DependentRotations.CutAngle

/-! The cut at letter i acts on one common finite sample space of n-words.
Taking opposite ends of two independent words gives exactly the product
marginal, hence domination follows directly from the cylinder inequality. -/

noncomputable section
namespace DependentRotations.Mixing
open Finset

variable {α : Type*} {n i j : ℕ}

def wordFrom (n : ℕ) (l : List α) (hl : l.length = n) : Fin n → α :=
  fun a => l.get (Fin.cast hl.symm a)

@[simp] theorem ofFn_wordFrom (l : List α) (hl : l.length = n) :
    List.ofFn (wordFrom n l hl) = l := by
  subst n
  exact List.ofFn_get l

@[simp] theorem wordFrom_ofFn (w : Fin n → α) (h : (List.ofFn w).length = n) :
    wordFrom n (List.ofFn w) h = w :=
  List.ofFn_injective (ofFn_wordFrom _ _)

def splice (i : ℕ) (w v : Fin n → α) : Fin n → α :=
  wordFrom n ((List.ofFn w).take i ++ (List.ofFn v).drop i) (by
    rw [List.length_append, List.length_take, List.length_drop, List.length_ofFn,
      List.length_ofFn]
    omega)

theorem ofFn_splice (i : ℕ) (w v : Fin n → α) :
    List.ofFn (splice i w v) = (List.ofFn w).take i ++ (List.ofFn v).drop i := by
  simp only [splice, ofFn_wordFrom]

theorem take_splice (hi : i ≤ n) (w v : Fin n → α) :
    (List.ofFn (splice i w v)).take i = (List.ofFn w).take i := by
  rw [ofFn_splice]
  simpa only [List.length_take, List.length_ofFn, min_eq_left hi] using
    (List.take_left (l₁ := (List.ofFn w).take i) (l₂ := (List.ofFn v).drop i))

theorem drop_splice (hi : i ≤ n) (w v : Fin n → α) :
    (List.ofFn (splice i w v)).drop i = (List.ofFn v).drop i := by
  rw [ofFn_splice]
  simpa only [List.length_take, List.length_ofFn, min_eq_left hi] using
    (List.drop_left (l₁ := (List.ofFn w).take i) (l₂ := (List.ofFn v).drop i))

variable [Fintype α] {p : List α → ℝ} {C : ℝ}

namespace StationaryWords

def sample (hs : StationaryWords p) (h : WordSource p C) (n : ℕ) : Mass (Fin n → α) where
  val := marginal p n
  pos _ := hs.pos _
  one := (h.weights n).total

theorem splice_sum (hs : StationaryWords p) (i j : ℕ) (f : List α → ℝ) :
    (∑ v : Fin (i+j) → α, p (List.ofFn v) *
      ∑ w : Fin (i+j) → α, p (List.ofFn w) * f (List.ofFn (splice i w v))) =
    ∑ u : Fin i → α, ∑ v : Fin j → α, p (List.ofFn u) * p (List.ofFn v) *
      f (List.ofFn u ++ List.ofFn v) := by
  have first (v : Fin (i+j) → α) :
      (∑ w : Fin (i+j) → α, p (List.ofFn w) * f (List.ofFn (splice i w v))) =
      ∑ u : Fin i → α, p (List.ofFn u) * f (List.ofFn u ++ (List.ofFn v).drop i) := by
    simp only [ofFn_splice]
    exact hs.mean_take (Nat.le_add_right i j) (fun l => f (l ++ (List.ofFn v).drop i))
  simp_rw [first, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have h := hs.mean_drop i j (fun l => p (List.ofFn u) * f (List.ofFn u ++ l))
  simp only [mean, smul_eq_mul] at h
  rw [h]
  exact sum_congr rfl fun v _ => by ring

theorem dominates (hs : StationaryWords p) (h : WordSource p C) (hi : i ≤ n) :
    (hs.sample h n).Dominates (splice i) C⁻¹ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  intro f hf
  let g (l : List α) := if hl : l.length = i+j then f (wordFrom (i+j) l hl) else 0
  have hg (l : List α) : 0 ≤ g l := by
    unfold g
    split
    · apply hf
    · exact le_rfl
  have hh (w : Fin (i+j) → α) : f w = g (List.ofFn w) := by
    simp [g]
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one h.one_le
  simp only [sample, marginal, hh]
  rw [hs.splice_sum, sum_words i j (fun l => p l * g l), mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((inv_mul_le_iff₀ hc).mpr (h.lower _ _)) (hg _)

end StationaryWords
end DependentRotations.Mixing
