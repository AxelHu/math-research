import PrimeObstruction.Substitution
import PrimeObstruction.Universal

/-! # Universal multiplier and sharpness with alternating exponents -/

noncomputable section
namespace PrimeObstruction.Integral
open Finset
open CayleyGame (pad)

variable {ι : Type*} {c : ℕ}

lemma pad_even (b : ι) (w : Signed ι) : Even (pad b w).length := by
  refine ⟨w.length, ?_⟩
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨x,t⟩
    cases t <;> simp [pad] at ih ⊢ <;> omega

lemma pad_score (b : ι) (w : Signed ι) (v : ι → ℤ) :
    score (signed true (pad b w)) v = score w (fun x => v x - v b) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨x,t⟩
    cases t <;> simp [pad, signed, score] at ih ⊢ <;> rw [ih] <;> ring

theorem alternating_universal [Fintype ι] (hc : 0 < c) (r : ι → ℤ)
    (hr : ∑ i, r i = 0) :
    ∃ l : List ι, Even l.length ∧
      (∀ v, score (signed true l) v = (multiplier c : ℤ) * ∑ i, r i * v i) ∧
      ∀ {Q : Type*} (π : ι → Q), PrimeObstruction.Series.Balanced r π →
        Passes ℤ c π (signed true l) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    refine ⟨[], by simp, ?_, ?_⟩
    · intro v
      simp [score, signed]
    · intro Q π _ L hL _
      cases L with
      | nil => exact (hL rfl).elim
      | cons v L => rfl
  | inr h =>
    obtain ⟨b⟩ := h
    obtain ⟨w, hw, hp⟩ := universal hc r
    refine ⟨pad b w, pad_even b w, ?_, ?_⟩
    · intro v
      rw [pad_score, hw]
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hr, zero_mul, sub_zero]
    · intro Q π hπ
      exact PrimeObstruction.Series.Word.pad_passes b (hp _ hπ)

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem alternating_full_upper (hc : 0 < c) {k : ℤ} (h : (multiplier c : ℤ) ∣ k) :
    ∃ l : List (Symbol σ), Even l.length ∧ Counts k (signed true l) ∧
      PassesFull ℤ c (signed true l) := by
  obtain ⟨m,rfl⟩ := h
  have he : ∑ i : Symbol σ, m * sign i = 0 := by
    rw [Fintype.sum_sum_type]
    simp [sign]
  obtain ⟨l,hl,hw,hp⟩ := alternating_universal hc _ he
  refine ⟨l, hl, fun i => ?_, fun π L hn hL => ?_⟩
  · rw [hw]
    simp [basis, mul_assoc]
  · exact hp _ (balanced_sign m π) (L.map (basis ℤ))
      (by simpa using hn) (by simpa using hL)

theorem alternating_full_iff (hc : 0 < c) (hs : c < Fintype.card σ) (k : ℤ) :
    (∃ l : List (Symbol σ), Even l.length ∧ Counts k (signed true l) ∧
      PassesFull ℤ c (signed true l)) ↔ (multiplier c : ℤ) ∣ k := by
  constructor
  · rintro ⟨l,_,h,hp⟩
    exact multiplier_dvd_counts hp h.odd hs
  · exact alternating_full_upper hc

end PrimeObstruction.Integral
