import CutOverlaps.HistoryPosteriorAnalyticPure

/-! Divide the entropy cost by the actual row length. Every new
sample can have a different row length and a different template. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open DistinctPressure.PacketGain.Guarding CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior.Analytic
open Components Phase
variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {n m d l k u t M : ℕ}
    {r : Atlas G} (z : r.Reserve)

variable {Y : Type*} [Fintype Y]

abbrev RowTest (a : Target G M n Y) (d l m t u : ℕ) :=
  Evidence z (Y := fun _ : Fin d => Y) (fun _ => a) id l m t u

namespace Evidence
variable {z} {a : Target G M n Y}
    (e : RowTest z a d l m t u)

def per (p : Y → ℝ) := e.price (wordLaw p d) / d

theorem iid {p : Y → ℝ} (hp : ∀ x, 0 < p x) (total : ∑ x, p x = 1)
    {b : ℝ} (nn : 0 ≤ b) :
    conditional p (a.tag t) (a.tag u) ≤ factor M n b (gamma z*l) * e.per p +
      if 0 < conditional p (a.tag t) (a.tag u) then slack b n else 0 := by
  have live : 0 < M := e.live
  letI : NeZero (M^n) := ⟨(pow_pos live n).ne'⟩
  have h := Template.row_average (n := n) e.nn e.one (fun _ => weight_nn z)
    (fun _ => weight_total z d l) hp total (a.code t) (a.code u) e.report
    (fun j x y same => e.bound j x y (funext same)) e.hd e.growth
    (show 1 ≤ (M:ℝ) by exact_mod_cast e.live) (by simp) nn
  rw [Target.price_eq] at h
  exact h

theorem nonnegative {p : Y → ℝ} (hp : ∀ x, 0 < p x) : 0 ≤ e.per p :=
  div_nonneg (e.price_nonneg (wordLaw_pos hp d)) (Nat.cast_nonneg _)

end Evidence

end CutOverlaps.History.Posterior.Analytic
