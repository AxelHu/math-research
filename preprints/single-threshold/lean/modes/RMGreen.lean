import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Occupation of a killed walk with arbitrary signed jumps -/

noncomputable section
open Filter Real
open scoped Classical BigOperators Topology
namespace RareSteps


variable {I : Type*} [Fintype I]

/-- Forward mass on the nonnegative half-line, with absorption at
a strictly negative state. The starting site is zero. -/
def alive (p : I → ℝ) (m : I → ℤ) : ℕ → ℤ → ℝ
  | 0, y => if y = 0 then 1 else 0
  | n+1, y => if 0 ≤ y then ∑ i, p i * alive p m n (y-m i) else 0

def visits (p : I → ℝ) (m : I → ℤ) (n : ℕ) (y : ℤ) :=
  ∑ k ∈ Finset.range n, alive p m k y

lemma killed (p : I → ℝ) (m : I → ℤ) (n : ℕ) {y : ℤ} (hy : y < 0) :
    visits p m n y = 0 := by
  apply Finset.sum_eq_zero
  intro k _
  cases k with
  | zero => exact if_neg (ne_of_lt hy)
  | succ k => exact if_neg (not_le.mpr hy)

lemma visits_succ (p : I → ℝ) (m : I → ℤ) (n : ℕ) {y : ℤ} (hy : 0 ≤ y) :
    visits p m (n+1) y = (if y=0 then 1 else 0) +
      ∑ i, p i * visits p m n (y-m i) := by
  rw [visits,Finset.sum_range_succ']
  simp only [alive,if_pos hy,visits,Finset.mul_sum]
  rw [Finset.sum_comm,add_comm]

/-- No symmetry or centering is needed. Only the probability of
a strictly positive increment appears in the bound. -/
theorem occupation {p : I → ℝ} (m : I → ℤ) (hp : ∀ i, 0 ≤ p i)
    (ht : ∑ i, p i = 1) {M : ℝ} (hm : 0 ≤ M)
    (up : 1 ≤ (∑ i, if 0 < m i then p i else 0)*M)
    (n : ℕ) (y : ℤ) : visits p m n y ≤ M := by
  induction n generalizing y with
  | zero => simpa [visits] using hm
  | succ n ih =>
    rcases lt_or_ge y 0 with h|h
    · rw [killed _ _ _ h]
      exact hm
    rw [visits_succ _ _ _ h]
    have hs : (∑ i, p i * M) = M := by rw [← Finset.sum_mul,ht,one_mul]
    by_cases hz : y = 0
    · subst y
      rw [if_pos rfl]
      have hu : (∑ i, if 0 < m i then p i else 0)*M +
          (∑ i, p i * visits p m n (0-m i)) ≤ M := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hs.le
        by_cases hi : 0 < m i
        · rw [if_pos hi,killed p m n (show 0-m i < 0 by omega),mul_zero,add_zero]
        rw [if_neg hi,zero_mul,zero_add]
        exact mul_le_mul_of_nonneg_left (ih _) (hp _)
      linarith only [hu,up]
    rw [if_neg hz,zero_add]
    exact le_trans (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (ih _) (hp _)) hs.le

end RareSteps
end
