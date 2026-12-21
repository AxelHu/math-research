import CutOverlaps.RowPrediction

/-! The current spell is the only contributor at this start.
The whole sum is one adapted test, giving one exchange fee. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Tariff
variable (θ : K → Fin 3) (D t : ℕ) (x : Samples q)

def ask (j : Fin m) :=
  if a.current s c q x D t j then a.prediction s c q θ D t j x else 0

def announced := ∑ j, a.ask s c q θ D t x j

theorem announced_range :
    0 ≤ a.announced s c q θ D t x ∧ a.announced s c q θ D t x ≤ limit K D := by
  by_cases h : ∃ j, a.current s c q x D t j
  · obtain ⟨j,hj⟩ := h
    rw [announced,sum_eq_single j,ask,if_pos hj]
    · exact a.prediction_range s c q θ D t j x
    · exact fun i _ hi => if_neg fun b => hi (current.unique b hj)
    exact fun hi => (hi (mem_univ _)).elim
  push Not at h
  simpa only [announced,ask,h,if_false,sum_const_zero,le_refl,true_and] using
    (show 0 ≤ limit K D from zero_le_one.trans (one_le D))

theorem tag_seen {u : ℕ} {y : Samples q} (hy : y ∈ ((a.frames s c).history q θ u).atPoint x)
    (j : Fin m) : a.tag s c q θ j y u = a.tag s c q θ j x u :=
  (Prod.mk.inj (congrFun (show (a.frames s c).test q θ u y = _ from hy) j)).2

theorem announced_visible :
    History.adapted (a.announced s c q θ D) ((a.frames s c).history q θ) (s := D) := by
  intro u v y hy
  have hh := (a.frames s c).earlier q θ (Nat.le_add_right u D) v hy
  refine sum_congr rfl fun j _ => ?_
  have same : a.current s c q y D u j ↔ a.current s c q v D u j :=
    ⟨fun h => h.known θ (by rw [((a.frames s c).history q θ u).stable hh]; exact
      ((a.frames s c).history q θ u).mem v),fun h => h.known θ hh⟩
  simp only [ask,same,prediction,a.stable_model s c q θ D u j v hh,
    a.residual_eq,a.tag_seen s c q θ v hy,a.tag_seen s c q θ v hh]

theorem announced_mean :
    Ledger.avg (Narrow.copies q) ((a.frames s c).history q θ t)
      (a.announced s c q θ D t) x ≤ a.rebate s c q θ D t x := by
  let w := a.frames s c
  have same (j) (y) (h : y ∈ (w.history q θ t).atPoint x) :
      a.current s c q y D t j ↔ a.current s c q x D t j := by
    unfold current tickAt productAt
    rw [(a.frames s c).same q θ h]
  unfold announced
  rw [Ledger.sample_eq,integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine sum_le_sum fun j _ => ?_
  rw [←Ledger.sample_eq _ _ (fun y => a.ask s c q θ D t y j)]
  by_cases h : a.current s c q x D t j
  · rw [if_pos h]
    refine le_trans ?_ (a.prediction_mean s c q θ D t j x)
    exact Ledger.avg_mono _ (w.history_live q θ t x) fun y hy =>
      le_of_eq (if_pos ((same j y hy).mpr h))
  rw [if_neg h]
  conv_rhs => rw [←Ledger.avg_fixed (Narrow.copies q) (w.history q θ t) x 0]
  exact Ledger.avg_mono _ (w.history_live q θ t x) fun y hy =>
    le_of_eq (if_neg fun bad => h ((same j y hy).mp bad))

theorem announced_cost {P : Measure (Samples q)} [IsProbabilityMeasure P]
    (law : Predict.marginals q P) (T : ℕ) (pos : 0 < D) :
    Ledger.total P T (a.announced s c q θ D) ≤ Ledger.total P T (a.rebate s c q θ D) +
      Window.risk D T K (Frames.excess q P) := by
  let w := a.frames s c
  have h := Ledger.exchange (Predict.support q P)
    (fun _ _ h => w.earlier q θ h) (w.history_live q θ)
    pos (one_le _) (a.announced_range s c q θ D)
    (a.announced_visible s c q θ D) T
  rw [Predict.excess q P law] at h
  have b := Ledger.monotone P T
    (g := Ledger.mix (Narrow.copies q) (w.history q θ) (a.announced s c q θ D))
    (h := a.rebate s c q θ D) (fun t _ x => a.announced_mean s c q θ D t x)
  exact (sub_le_iff_le_add'.mp (abs_le.mp h).2).trans (add_le_add b le_rfl)

end CutOverlaps.Dictionary.Layout
