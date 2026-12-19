import MovingExceptions.Moment
import Mathlib.Algebra.BigOperators.Fin

/-! A weighted union bound with a different choice of forbidden words
after each successful history. No measurable choice of witnesses on
the parameter space is needed. -/
namespace MovingExceptions
open MeasureTheory Finset

variable {ι : Type*} [Fintype ι]

noncomputable def miss (p : Prop) : ℝ := by
  classical
  exact if p then 0 else 1

theorem miss_nonneg (p : Prop) : 0 ≤ miss p := by
  unfold miss
  split <;> simp

theorem miss_le_one (p : Prop) : miss p ≤ 1 := by
  unfold miss
  split <;> simp

theorem adaptive_union_bound {d : ℕ} (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (good : ∀ n : ℕ, (Fin n → ι) → Prop) (start : ∀ t, good 0 t)
    {ε : ℝ} (hε : 0 ≤ ε)
    (step : ∀ n < d, ∀ t, good n t →
      ∑ i, w i * miss (good (n+1) (Fin.snoc t i)) ≤ ε) :
    ∑ t : Fin d → ι, (∏ j, w (t j)) * miss (good d t) ≤ d * ε := by
  induction d with
  | zero => simp [miss,start]
  | succ d ih =>
    specialize ih (fun n hn => step n (by omega))
    let W (t : Fin d → ι) := ∏ j, w (t j)
    have htotal : ∑ t, W t ≤ 1 := by
      unfold W
      rw [← Fintype.sum_pow]
      exact pow_le_one₀ (sum_nonneg fun i _ => hw i) hs
    have hb (t : Fin d → ι) :
        ∑ i, w i * miss (good (d+1) (Fin.snoc t i)) ≤ miss (good d t) + ε := by
      by_cases ht : good d t
      · exact (step d (by omega) t ht).trans (le_add_of_nonneg_left (miss_nonneg _))
      have hk : miss (good d t) = 1 := by simp [miss,ht]
      rw [hk]
      exact (sum_le_sum (fun i _ => mul_le_of_le_one_right (hw i) (miss_le_one _))).trans
        (hs.trans (le_add_of_nonneg_right hε))
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (d+1) => ι)),Fintype.sum_prod_type,
      sum_comm]
    calc
      _ = ∑ t : Fin d → ι, W t *
          ∑ i, w i * miss (good (d+1) (Fin.snoc t i)) := by
        apply sum_congr rfl
        intro t _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        change (∏ j, w ((Fin.snoc t i : Fin (d+1) → ι) j)) *
          miss (good (d+1) (Fin.snoc t i)) = _
        rw [Fin.prod_univ_castSucc]
        simp [W,mul_assoc]
      _ ≤ ∑ t, W t * (miss (good d t) + ε) := by
        exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hb t)
          (prod_nonneg fun j _ => hw (t j))
      _ ≤ d * ε + ε := by
        simp only [mul_add,sum_add_distrib,← sum_mul]
        exact add_le_add ih (mul_le_of_le_one_left hε htotal)
      _ = _ := by rw [Nat.cast_succ,add_mul,one_mul]

theorem adaptive_incidence {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (hμ : μ.real Set.univ ≤ 1) {d : ℕ} (hd : 0 < d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (E : ι → Set α) (he : ∀ i, MeasurableSet (E i))
    {a δ ε : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (thick : ∀ i, a ≤ μ.real (E i))
    (good : ∀ n : ℕ, (Fin n → ι) → Prop) (start : ∀ t, good 0 t)
    (step : ∀ n < d, ∀ t, good n t →
      ∑ i, w i * miss (good (n+1) (Fin.snoc t i)) ≤ ε)
    (joint : ∀ t : Fin d → ι, good d t → μ.real (⋂ i, E (t i)) ≤ δ) :
    (a * ∑ i, w i) ^ d ≤ δ + d * ε := by
  apply incidence_moment hμ hd w hw hs E he ha hδ thick (fun t => miss (good d t))
  · intro t
    by_cases ht : good d t
    · exact (joint t ht).trans (le_add_of_nonneg_right (miss_nonneg _))
    have h1 : miss (good d t) = 1 := by simp [miss,ht]
    rw [h1]
    exact (measureReal_mono (Set.subset_univ _)).trans (hμ.trans (le_add_of_nonneg_left hδ))
  · exact adaptive_union_bound w hw hs good start hε step

end MovingExceptions
