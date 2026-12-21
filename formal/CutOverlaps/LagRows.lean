import CutOverlaps.EliminationReal

/-! A one-sided deterministic estimate for arbitrary
exceptional sets. At a fixed level the rows whose remaining
sum is small together cost at most the threshold. -/

noncomputable section
open Finset
namespace CutOverlaps.Lags

variable {S : Finset ℕ} {f : ℕ → ℝ} {L : ℝ}

def after (S : Finset ℕ) (i : ℕ) := S.filter (fun j => i ≤ j)

def suffix (S : Finset ℕ) (f : ℕ → ℝ) (i : ℕ) := ∑ j ∈ after S i, f j

def unpaid (S : Finset ℕ) (f : ℕ → ℝ) (L : ℝ) :=
  S.filter (fun i => suffix S f i ≤ L)

def charged (S : Finset ℕ) (f : ℕ → ℝ) (L : ℝ) (i : ℕ) :=
  if suffix S f i ≤ L then 0 else f i

theorem uncharged (nn : ∀ i, 0 ≤ f i) (pos : 0 < L) :
    ∑ i ∈ unpaid S f L, f i ≤ L := by
  by_cases live : (unpaid S f L).Nonempty
  · let i := (unpaid S f L).min' live
    have small : suffix S f i ≤ L := (mem_filter.mp (min'_mem _ live)).2
    refine le_trans (b := ∑ j ∈ after S i, f j) ?_ small
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => nn j)
    intro j hj
    exact mem_filter.mpr ⟨(mem_filter.mp hj).1,min'_le _ _ hj⟩
  rw [not_nonempty_iff_eq_empty.mp live,sum_empty]
  exact pos.le

theorem column (S : Finset ℕ) (nn : ∀ i, 0 ≤ f i) (pos : 0 < L) :
    ∑ i ∈ S, f i ≤ L + ∑ i ∈ S, charged S f L i := by
  refine le_trans ?_ (add_le_add (uncharged (S := S) nn pos) le_rfl)
  rw [unpaid,sum_filter,←sum_add_distrib]
  exact sum_le_sum fun i _ => by unfold charged; split <;> simp

theorem charged_bound (S : Finset ℕ) (nn : ∀ i, 0 ≤ f i) (pos : 0 < L) (i : ℕ) :
    charged S f L i ≤ f i ∧ charged S f L i ≤
      (∑ j ∈ after S i, f i * f j) / L := by
  rw [←mul_sum,le_div_iff₀ pos]
  unfold charged
  split
  · rw [zero_mul]
    exact ⟨nn i,mul_nonneg (nn i) (sum_nonneg fun j _ => nn j)⟩
  next high => exact ⟨le_rfl,mul_le_mul_of_nonneg_left (lt_of_not_ge high).le (nn _)⟩

end CutOverlaps.Lags
