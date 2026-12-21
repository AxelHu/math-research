import CutOverlaps.RelativeClock

/-! Sum the k-window experiments over their actual lengths. This is
an exact deterministic reindexing before integration on the joint law. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)

variable (P : Measure (Samples q)) [IsProbabilityMeasure P]

theorem reindex_total (f : Fin m → ℕ → Samples q → ℝ) :
    Ledger.total P (r.horizon N) (fun t x => a.liveSum s c q k t x f) =
      ∑ j, Ledger.total P (r.horizon (a.len j)) (fun h x =>
        if a.activeRow s c q k j h x then f j (a.localTime s c q j h x) x else 0) := by
  unfold Ledger.total liveSum
  simp_rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [sum_comm]
  exact sum_congr rfl fun j _ => a.row_reindex r c q k j x (fun t => f j t x)

theorem score_total :
    Ledger.total P (r.horizon N) (a.scoreAt s c q θ k δ) =
      ∑ j, Ledger.total P (r.horizon (a.len j)) (a.relativeScore s c q θ k δ j) := by
  unfold scoreAt
  rw [a.reindex_total r c q k P]
  refine sum_congr rfl fun j _ => ?_
  congr 1
  funext h x
  rw [relativeScore,History.selectTest,testTrial,a.trial_ok s c q k j h x]
  rfl

theorem target_total (v : ℝ) :
    Ledger.total P (r.horizon N) (a.permit s c q k v) =
      ∑ j, Ledger.total P (r.horizon (a.len j)) (a.rowTarget s c q k j v) :=
  a.reindex_total r c q k P (fun _ _ _ => v)

theorem permit_total (v : ℝ) :
    Ledger.total P (r.horizon N) (a.permit s c q k v) =
      v * ∫ x, (∑ j, (a.validLength s c q k j x:ℝ)) ∂P := by
  rw [a.target_total,←integral_const_mul]
  unfold Ledger.total
  simp_rw [←integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [a.unit_price r c q k,mul_sum]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable (s) in
theorem count_lower (x : Samples q) :
    (a.tickAt s c q m x:ℝ) ≤ ∑ j, (a.validLength s c q k j x:ℝ) + m*k := by
  let J (i) := (a.tickAt s c q i x:ℝ)
  have diff (j : Fin m) : J (j.val+1) - J j.val ≤
      a.validLength s c q k j x + (k:ℝ) := by
    rw [sub_le_iff_le_add]
    have e : a.tickAt s c q (j.val+1) x ≤
        a.validLength s c q k j x + k + a.tickAt s c q j.val x := by
      unfold validLength
      omega
    unfold J
    exact_mod_cast e
  have h := sum_le_sum (s := univ) (fun j _ => diff j)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i => J (i+1)-J i),sum_range_sub] at h
  unfold J at h
  rw [tick_zero,Nat.cast_zero,sub_zero] at h
  exact h

end CutOverlaps.Dictionary.Layout
