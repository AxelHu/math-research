import CutOverlaps.RowDigits

/-! Each active start carries a constant overhead. Starts crossing either
endpoint pay for the full block; the endpoint price is not multiplied by
the time horizon. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Tariff
variable (θ : K → Fin 3) (D t : ℕ) (x : Samples q) (j : Fin m)

def seam (K : Type*) [Fintype K] (D : ℕ) := 1 + Tariff.limit K D + Tariff.dim K

theorem seam_nn : 0 ≤ seam K D :=
  add_nonneg (add_nonneg zero_le_one (zero_le_one.trans (one_le D))) dim_nn

def frameFee := if a.current s c q x D t j then 1+Tariff.dim K else 0

def edgeFee := seam K D * (Frames.strip D (a.tickAt s c q j.val x) t +
  Frames.strip D (a.tickAt s c q (j.val+1) x) t)

def payment := a.ask s c q θ D t x j + a.frameFee s c q D t x j + a.edgeFee s c q D t x j

theorem edge_nn : 0 ≤ a.edgeFee s c q D t x j :=
  mul_nonneg (seam_nn D) (add_nonneg (Frames.strip_nn _ _ _) (Frames.strip_nn _ _ _))

theorem edge_covers (off : ¬a.current s c q x D t j)
    (change : a.rowTick s c q j (t+D) x ≠ a.rowTick s c q j t x) :
    seam K D ≤ a.edgeFee s c q D t x j := by
  apply le_mul_of_one_le_right (seam_nn D)
  unfold rowTick at change
  unfold current at off
  unfold Frames.strip
  split_ifs <;> first | (norm_num; done) | omega

variable (P : Measure (Samples q)) [IsProbabilityMeasure P]

theorem cost_le_payment (live : 0 < P.real ((a.rowInfo s c q θ j t).atPoint x)) :
    Ledger.cost P (a.rowInfo s c q θ j t) (a.digits s c q θ j D t) x ≤
      Ledger.avg P (a.rowInfo s c q θ j t) (fun y => a.payment s c q θ D t y j) x := by
  let C := a.rowInfo s c q θ j t
  let Z := a.digits s c q θ j D t
  have b : Ledger.avg P C (fun y => size (Z y)) x ≤ Tariff.dim K*2^D := by
    conv_rhs => rw [←Ledger.avg_fixed P C x (Tariff.dim K*2^D)]
    exact Ledger.avg_mono P live fun y _ => a.digits_size s c q θ j D t y
  by_cases h : a.current s c q x D t j
  · let w := a.model s c q θ D t j x
    let f y := capped (limit K D) (w.atom (Z y))
    have e : Ledger.avg P C (fun y => size (Z y)) x / 2^D ≤ Tariff.dim K :=
      (div_le_iff₀ (by positivity)).mpr b
    refine (Ledger.cost_bound P C Z x D (valid_atom w)).trans ?_
    have r : Ledger.avg P C (fun y => f y + (1+Tariff.dim K)) x ≤
        Ledger.avg P C (fun y => a.payment s c q θ D t y j) x := by
      apply Ledger.avg_mono P live
      intro y hy
      have on := (prefix_current hy.1 D t).mpr h
      have eq : f y = a.prediction s c q θ D t j y := by
        unfold f Z w
        rw [a.digits_true s c q θ j D t y on,prediction,h.row_model hy]
      rw [eq,payment,ask,frameFee,if_pos on,if_pos on]
      exact le_add_of_nonneg_right (a.edge_nn s c q D t y j)
    rw [Ledger.avg_add,Ledger.avg_fixed] at r
    exact (add_le_add le_rfl e).trans (by
      change (1 + Ledger.avg P C f x) + Tariff.dim K ≤ _
      linarith only [r])
  have pay : a.edgeFee s c q D t x j = Ledger.avg P C
      (fun y => a.payment s c q θ D t y j) x := by
    conv_lhs => rw [←Ledger.avg_fixed P C x (a.edgeFee s c q D t x j)]
    apply Ledger.avg_equal P live
    intro y hy
    rw [payment,ask,frameFee,if_neg (mt (prefix_current hy.1 D t).mp h),
      if_neg (mt (prefix_current hy.1 D t).mp h),zero_add,zero_add,edgeFee,edgeFee,(prefix_clock hy.1).1,(prefix_clock hy.1).2]
  refine le_trans ?_ pay.le
  by_cases idle : a.rowTick s c q j (t+D) x = a.rowTick s c q j t x
  · rw [a.idle_cost s c q θ j D t x P live idle]
    exact a.edge_nn s c q D t x j
  apply (Ledger.rough_cost P C Z x D).trans
  apply le_trans _ (a.edge_covers s c q D t x j h idle)
  exact add_le_add (add_le_add le_rfl (min_le_right _ _))
    ((div_le_iff₀ (by positivity)).mpr b)

theorem paid_step :
    a.rowPrice s c q θ j P (t+D) - a.rowPrice s c q θ j P t ≤
      ∫ y, a.payment s c q θ D t y j ∂P := by
  apply (a.row_step s c q θ j D t P).trans
  rw [←Ledger.avg_cost P (a.rowInfo s c q θ j t) (fun y => a.payment s c q θ D t y j)]
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  filter_upwards [Kernel.live (a.rowInfo s c q θ j t) P] with y hy
  exact a.cost_le_payment s c q θ D t y j P hy

end CutOverlaps.Dictionary.Layout
