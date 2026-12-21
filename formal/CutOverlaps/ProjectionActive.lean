import CutOverlaps.ProjectionForecast

/-! A single bounded test per absolute start. Its lag is k even for
a packet of many windows. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))

open Packet
variable (θ : K → Fin 3) (k : ℕ) (δ : ℝ)

variable (t : ℕ) (x : Samples q)

def liveSum (f : Fin m → ℕ → Samples q → ℝ) :=
  ∑ j, if a.current s c q x k t j then f j t x else 0

def scoreAt := a.liveSum s c q k t x (a.scored s c q θ k δ)

def permit (r : ℝ) (t : ℕ) (x : Samples q) := a.liveSum s c q k t x (fun _ _ _ => r)

theorem live_value {j : Fin m} (h : a.current s c q x k t j)
    (f : Fin m → ℕ → Samples q → ℝ) :
    a.liveSum s c q k t x f = f j t x := by
  rw [liveSum,sum_eq_single j,if_pos h]
  · exact fun i _ hi => if_neg fun e => hi (e.unique h)
  exact fun hi => (hi (mem_univ _)).elim

theorem live_blank (bad : ¬(a.frames s c).interior q k t x)
    (f : Fin m → ℕ → Samples q → ℝ) :
    a.liveSum s c q k t x f = 0 := by
  have e (j) : ¬a.current s c q x k t j := fun h => bad h.interior
  simp only [liveSum,e,if_false,sum_const_zero]

theorem scoreAt_range (hd : 0 ≤ δ) :
    0 ≤ a.scoreAt s c q θ k δ t x ∧ a.scoreAt s c q θ k δ t x ≤ capScore K k δ := by
  rw [scoreAt]
  by_cases hi : (a.frames s c).interior q k t x
  · obtain ⟨j,h⟩ := interior_iff.mp hi
    rw [a.live_value s c q k t x h]
    exact a.bidAgainst_range s c q θ k δ j _ t x hd
  rw [a.live_blank s c q k t x hi]
  exact ⟨le_rfl,zero_le_one.trans (score_one _ _ hd)⟩

theorem scoreAt_seen :
    History.adapted (a.scoreAt s c q θ k δ) ((a.frames s c).history q θ) (s := k) := by
  intro l z y hy
  unfold scoreAt liveSum
  refine sum_congr rfl fun j _ => ?_
  have e : a.current s c q y k l j ↔ a.current s c q z k l j := by
    unfold current tickAt productAt
    rw [(a.frames s c).same q θ hy]
  simp only [e,a.scored_known s c q θ k δ j l z hy]

theorem scoreAt_quote :
    Ledger.mix (Narrow.copies q) ((a.frames s c).history q θ) (a.scoreAt s c q θ k δ) t x +
      a.stage s c q θ k δ t x ≤ a.rebate s c q θ k t x +
        a.permit s c q k (2*δ*k) t x + |1+blur K| := by
  let w := a.frames s c
  let Q := Narrow.copies q
  let C := w.history q θ t
  have live := w.history_live q θ t x
  by_cases hi : w.interior q k t x
  · obtain ⟨j,h⟩ := interior_iff.mp hi
    have eq : Ledger.mix Q (w.history q θ) (a.scoreAt s c q θ k δ) t x =
        Ledger.avg Q C (a.scored s c q θ k δ j t) x :=
      Ledger.avg_equal Q live (fun y hy => a.live_value s c q k t y (h.known θ hy) _)
    rw [eq,a.stage_eq s c q θ k δ t x h,h.rebate_eq θ,permit,a.live_value s c q k t x h]
    exact (a.scored_upper s c q θ k δ j t x).trans (add_le_add le_rfl (le_abs_self _))
  have eq : Ledger.mix Q (w.history q θ) (a.scoreAt s c q θ k δ) t x = 0 := by
    conv_rhs => rw [←Ledger.avg_fixed Q C x 0]
    exact Ledger.avg_equal Q live (fun y hy => a.live_blank s c q k t y
      (mt (w.interior_known q k t x θ hy).mp hi) _)
  have reb : a.rebate s c q θ k t x = 0 :=
    a.live_blank s c q k t x hi (fun j u z => a.debit s c q θ k u z j)
  rw [eq,reb,a.stage_zero s c q θ k δ t x hi,permit,a.live_blank s c q k t x hi]
  exact le_add_of_nonneg_right (abs_nonneg _)

end CutOverlaps.Dictionary.Layout
