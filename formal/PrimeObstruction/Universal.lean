import PrimeObstruction.Realization
import PrimeObstruction.ExpCharacter
import PrimeObstruction.Multiple
import Mathlib.Data.Fintype.Sum

/-!
# Optimal universal multiplier for ordered cancellation through degree c

The same word works simultaneously for every balanced question map.
The alphabet in each column may be infinite.
-/

noncomputable section
namespace PrimeObstruction.Integral

open Finset Series

variable {ι : Type*} {c : ℕ}

lemma score_linear (w : Signed ι) (v : ι → ℤ) :
    coefficient [v] w = score w v := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨x,b⟩
    cases b
    · rw [coefficient_backward, ih]
      simp [coefficient, score, add_comm, sub_eq_add_neg]
    · rw [coefficient_forward, ih]
      simp [coefficient, score, add_comm]

/-- Integer coefficients, arbitrary finite row alphabet, and no bound
    on the number of columns. -/
theorem universal [Fintype ι] (hc : 0 < c) (r : ι → ℤ) :
    ∃ w : Signed ι, (∀ v, score w v = (multiplier c : ℤ) * ∑ i, r i * v i) ∧
      ∀ {Q : Type*} (π : ι → Q), Balanced r π → Passes ℤ c π w := by
  obtain ⟨w, hw⟩ := Word.realization (exponential_character hc r)
  refine ⟨w, fun v => ?_, ?_⟩
  · rw [← score_linear, hw [v] (by simpa using hc), exponential_linear]
  · intro Q π hπ L hn hl
    rw [hw _ (by simpa [pull] using hl)]
    exact exponential_balanced hc hπ L hn hl

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def sign : Symbol σ → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

def Counts (k : ℤ) (w : Signed (Symbol σ)) : Prop :=
  ∀ i : Symbol σ, score w (basis ℤ i) = k * sign i

omit [Fintype σ] in
lemma Counts.odd {w : Signed (Symbol σ)} {k : ℤ} (h : Counts k w) :
    OddCounts k w := by
  intro i
  rw [h]
  simp [sign]

omit [DecidableEq σ] in
lemma balanced_sign (m : ℤ) (π : Equiv.Perm σ) :
    Balanced (fun x => m * sign x) (permutation π) := by
  intro v
  rw [Fintype.sum_sum_type]
  simp [sign, permutation, ← mul_sum, Equiv.sum_comp π v]

theorem full_upper (hc : 0 < c) {k : ℤ} (h : (multiplier c : ℤ) ∣ k) :
    ∃ w : Signed (Symbol σ), Counts k w ∧ PassesFull ℤ c w := by
  obtain ⟨m,rfl⟩ := h
  obtain ⟨w,hc',hp⟩ := universal hc (fun i : Symbol σ => m * sign i)
  refine ⟨w, fun i => ?_, fun π L hn hl => ?_⟩
  · rw [hc']
    simp [basis, mul_assoc]
  · exact hp _ (balanced_sign m π) (L.map (basis ℤ))
      (by simpa using hn) (by simpa using hl)

/-- The full table attains the universal bound exactly, including
    composite degrees and prime powers. -/
theorem full_iff (hc : 0 < c) (hs : c < Fintype.card σ) (k : ℤ) :
    (∃ w : Signed (Symbol σ), Counts k w ∧ PassesFull ℤ c w) ↔
      (multiplier c : ℤ) ∣ k := by
  constructor
  · rintro ⟨w,hw,hp⟩
    exact multiplier_dvd_counts hp hw.odd hs
  · exact full_upper hc

end PrimeObstruction.Integral
