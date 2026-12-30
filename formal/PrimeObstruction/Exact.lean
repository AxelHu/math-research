import PrimeObstruction.Erased
import PrimeObstruction.SymUpper

/-! # Exact cancellation and prime support -/

noncomputable section
namespace PrimeObstruction.Integral

open Finset Symmetric

variable {σ : Type*} [Fintype σ]

/-- Positive multiplicities of the incidence line realized by actual
    matching deletions at all permutations. Zero is also allowed. -/
def Exact (σ : Type*) [Fintype σ] (k : ℕ) : Prop :=
  ∃ l : List (Symbol σ), CayleyGame.Cancels player l ∧
    ∀ f : Symbol σ → ℤ, CayleyGame.alternating f l =
      (k : ℤ) * ((∑ i, f (.inl i)) - ∑ j, f (.inr j))

theorem Exact.multiple {k : ℕ} (h : Exact σ k) :
    multiplier (Fintype.card σ - 1) ∣ k := by
  classical
  by_cases hs : 0 < Fintype.card σ
  · obtain ⟨l,hl,hk⟩ := h
    have ho : OddCounts (k : ℤ) (signed true l) := by
      intro i
      rw [alternating_score, hk]
      simp [basis]
    have hm : PassesFull ℤ (Fintype.card σ-1) (signed true l) :=
      fun π => erased_through _ (hl π) _ _
    exact Int.natCast_dvd_natCast.mp (multiplier_dvd_counts hm ho (by omega))
  · rw [show Fintype.card σ - 1 = 0 by omega]
    simp [multiplier]

theorem exact_spectrum (hs : 2 ≤ Fintype.card σ) {p : ℕ} (hp : p.Prime) :
    (∀ k : ℕ, Exact σ k → p ∣ k) ↔ p < Fintype.card σ := by
  constructor
  · intro h
    obtain ⟨k,_,hk,l,hl,he⟩ := small_prime_support σ σ hs rfl
    exact hk p hp (h k ⟨l,hl,he⟩)
  · intro hl k h
    exact dvd_trans (dvd_multiplier hp.one_le (by omega)) h.multiple

lemma below_prime {c p : ℕ} (hp : p.Prime) (hc : c < p) : ¬ p ∣ multiplier c := by
  have h : multiplier c ∣ c.factorial := multiplier_dvd (fun _ hi hle =>
    Nat.dvd_factorial (Nat.lt_of_succ_le hi) hle)
  exact fun hd => hc.not_ge (hp.dvd_factorial.mp (hd.trans h))

theorem avoids_at_lower_degree [DecidableEq σ] {p : ℕ} (hp : p.Prime)
    (hs : p < Fintype.card σ) :
    ∃ k : ℕ, (¬ p ∣ k) ∧ ∃ l : List (Symbol σ), Even l.length ∧
      Counts (k : ℤ) (signed true l) ∧ PassesFull ℤ (p-1) (signed true l) := by
  have h := hp.two_le
  refine ⟨multiplier (p-1), below_prime hp (by omega), ?_⟩
  exact (alternating_full_iff (by omega) (by omega) _).mpr (dvd_refl _)

end PrimeObstruction.Integral
