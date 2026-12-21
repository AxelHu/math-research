import CutOverlaps.SpellingBudget

/-! One row can be active at each start, while a seam can be crossed
from at most D starts. These different counts keep the leading constant
independent of the window size. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Ledger

variable {F I : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] [Fintype I] (P : Measure F) [IsProbabilityMeasure P]

theorem by_row (T : ℕ) (f : ℕ → F → I → ℝ) :
    (∑ j, total P T (fun t x => f t x j)) = total P T (fun t x => ∑ j, f t x j) := by
  unfold total
  rw [sum_comm]
  exact sum_congr rfl fun t _ =>
    (integral_finset_sum _ (fun _ _ => Integrable.of_finite)).symm

theorem by_sample (T : ℕ) (f : ℕ → F → ℝ) {B : ℝ}
    (bound : ∀ x, ∑ t ∈ range T, f t x ≤ B) : total P T f ≤ B := by
  have h := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite
    (show (fun x => ∑ t ∈ range T, f t x) ≤ fun _ => B from bound)
  rwa [integral_finset_sum _ (fun _ _ => Integrable.of_finite),integral_const,
    probReal_univ,one_smul] at h

end CutOverlaps.Dictionary.Ledger

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


variable (θ : K → Fin 3) (D T : ℕ) (P : Measure (Samples q)) [IsProbabilityMeasure P]

theorem frame_total :
    Ledger.total P T (fun t x => ∑ j, a.frameFee s c q D t x j) ≤ T*(1+Tariff.dim K) := by
  apply Ledger.bound
  intro t _ x
  by_cases h : ∃ j, a.current s c q x D t j
  · obtain ⟨j,hj⟩ := h
    rw [sum_eq_single j,frameFee,if_pos hj]
    · exact fun i _ hi => if_neg fun b => hi (current.unique b hj)
    exact fun hi => (hi (mem_univ _)).elim
  push Not at h
  simp only [frameFee,h,if_false,sum_const_zero]
  exact add_nonneg zero_le_one Tariff.dim_nn

theorem edge_total (j : Fin m) :
    Ledger.total P T (fun t x => a.edgeFee s c q D t x j) ≤ seam K D * (D+(D:ℝ)) := by
  apply Ledger.by_sample
  intro x
  unfold edgeFee
  rw [←mul_sum,sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (Frames.strip_cost _ _ _)
    (Frames.strip_cost _ _ _)) (seam_nn D)

theorem payment_total :
    (∑ j, Ledger.total P T (fun t x => a.payment s c q θ D t x j)) ≤
      Ledger.total P T (a.announced s c q θ D) + T*(1+Tariff.dim K) +
        m*(seam K D * (D+(D:ℝ))) := by
  have h := sum_le_sum (s := univ) fun j _ => a.edge_total s c q D T P j
  rw [Ledger.by_row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [Ledger.by_row]
  simp only [payment,sum_add_distrib,Ledger.add]
  exact add_le_add (add_le_add le_rfl (a.frame_total s c q D T P)) h

def opening (K : Type*) [Fintype K] (D : ℕ) :=
  D*startFee K D + seam K D * (D+(D:ℝ))

theorem paid_rows (norm : normalized s c) (room : ∀ x, a.tickAt s c q m x ≤ T)
    (law : Predict.marginals q P) (pos : 0 < D) :
    D*(∑ j, a.lastPrice s c q θ j P) ≤
      Ledger.total P T (a.rebate s c q θ D) + T*(1+Tariff.dim K) +
        m*opening K D + Window.risk D T K (Frames.excess q P) := by
  have h := sum_le_sum (s := univ) fun j _ =>
    a.row_telescope s c q θ j P norm D T fun x => (a.tick_mono s c q x j.isLt).trans (room x)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  unfold opening
  linarith only [h.trans (a.payment_total s c q θ D T P),a.announced_cost s c q θ D law T pos]

end CutOverlaps.Dictionary.Layout
