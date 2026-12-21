import CutOverlaps.RowRecovery

/-! Chain the spelling costs only once. In particular the gain from
revealing the preceding spellings is bounded by total correlation with
no extra factor for the number of rows. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


open Cells
variable (θ : K → Fin 3) (P : Measure (Samples q)) [IsProbabilityMeasure P]

theorem past_succ (j : Fin m) : past q (j.val+1) =
    (past q j.val).pair (Shared.index q j) := by
  apply Cells.ext
  intro x
  apply Set.ext
  intro y
  rw [past_iff]
  constructor
  · exact fun h => ⟨past_iff.mpr fun i hi => h i (by omega),h j (Nat.lt_succ_self _)⟩
  intro h i hi
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with b|e
  · exact past_iff.mp h.1 i b
  rw [Fin.ext e]
  exact h.2

theorem chain_cost :
    ∑ j : Fin m, entropy P Set.univ (Shared.index q j) (past q j.val) = price P id := by
  let h b := entropy P Set.univ (past q b) (blank _)
  have step (j : Fin m) : entropy P Set.univ (Shared.index q j) (past q j.val) =
      h (j.val+1) - h j.val := by
    unfold h
    rw [past_succ,Shared.chain,pair_unit]
    ring
  have start : h 0 = 0 := Shared.known P fun _ _ _ =>
    past_iff.mpr (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  have all : past q m = label id := by
    apply Cells.ext
    intro x
    apply Set.ext
    intro y
    rw [past_iff]
    exact ⟨fun f => funext fun i => f i i.isLt,
      fun e => by rw [show y = x from e]; exact fun _ _ => rfl⟩
  simp only [step]
  rw [Fin.sum_univ_eq_sum_range (fun i => h (i+1)-h i) m,sum_range_sub,start,sub_zero]
  unfold h
  rw [all]
  rfl

theorem last_budget (law : Predict.marginals q P) :
    (∑ j, a.rowReading s c q j P) ≤
      (∑ j, a.lastPrice s c q θ j P) + m*Natural.fee K (Natural.width K) +
      (Frames.separate q - price P id) := by
  have h := sum_le_sum (s := univ) fun j _ => a.last_credit s c q θ j P
  simp only [sum_add_distrib,Shared.marginal q P law,chain_cost,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  unfold Frames.separate
  linarith only [h]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A} (hp : p.Positive)

theorem spelling_budget :
    (∑ j, Natural.conditioned s c p (a.len j)) ≤
      (∑ j, a.lastPrice s c (a.laws hp) θ j (a.joint hp)) +
        m*Natural.fee K (Natural.width K) +
        (Frames.separate (a.laws hp) - price (a.joint hp) id) := by
  simpa only [charged_word] using
    a.last_budget s c (a.laws hp) θ (a.joint hp) (a.marginal hp)

end CutOverlaps.Dictionary.Layout
