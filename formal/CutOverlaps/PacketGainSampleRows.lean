import CutOverlaps.PacketGainSampleBudget
import CutOverlaps.HistoryStageChecks

/-! Clock geometry and full-record recovery for the separated
branch, simultaneously for all report lengths. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Components TestGeometry Pressure Pressure.Interval
open CutOverlaps.History.Cylinder
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

open Filter
namespace Stage


variable {s : ℕ} [NeZero s] {θ τ : ℝ} {f g : σ}
    {p : ℕ → LipEnd unitInterval → ℝ}
    (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (h : Invariant G K) (valid : ∀ n, G.family.system.Target n (p n))
    (marks : Fin s → Piece G)


theorem single_rows {F : ℕ} (geom : Geometry G K f g)
    (pos : 0 < θ) (small : θ < 1/2) (tol : 0 < τ)
    (test : ∀ᶠ n : ℕ in atTop, OneTests G analytic (anchor G f (portion (θ/4) n)) marks n 2 F θ)
    (u : ℕ → ℕ) (hn : ∀ i, 0 < u i) (grow : Tendsto u atTop atTop) :
    let t := (portion (θ/4)) ∘ u
    let q := fun i => (simple G f g marks (t i)).draw analytic h (valid (u i)) (hn i)
    RowChecks q u (fun _ => id) θ τ := by
  intro t q
  obtain ⟨N,large⟩ := exists_nat_ge (max (2+4:ℝ) (θ+letterCost G))
  have len : 2+4 ≤ N := by exact_mod_cast (le_max_left _ _).trans large
  have budget := grow.eventually (single_budget f g analytic h valid marks pos small
    len ((le_max_right _ _).trans large) test)
  have prepared : ∀ᶠ i in atTop, Clock.Prepared G (q i) f g N (u i) (t i) (t i) :=
    budget.mono fun i ok => (ok (hn i)).1
  have part : 0 < θ/4 := by positivity
  obtain ⟨J,j⟩ := portion_ratio part
  have bound : ∀ᶠ i in atTop, t i ≤ N*u i :=
    Eventually.of_forall fun i => (portion_le (by linarith only [small]) _).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < N))
  have rows := geom N u t t q grow ((portion_tendsto part).comp grow)
    ⟨J,Eventually.of_forall fun i => j (u i)⟩ bound prepared F (τ/5) (by positivity)
  exact row_checks (F := F) (lab := fun _ => id) tol.le le_rfl rows (budget.mono fun i ok => (ok (hn i)).2)

end Stage
end DistinctPressure.PacketGain
