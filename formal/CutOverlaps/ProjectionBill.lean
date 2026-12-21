import CutOverlaps.DirectionLoss

/-! At every valid start charge the canonical current-row loss with
the very same physical anchor as the single-copy bill. This choice is
defined on the entire reference product space, including points of
zero probability for the stationary spelling law. -/
noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer

variable {A K : Type*} [Fintype K] {N n m : ℕ} {S : Finset ℕ}
    (a : Layout N n m S) (s : A → RatioMark K) (c : A → Space K)
    (q : Fin m → Law (Path A))


variable (θ : K → Fin 3) (b : Frames.Pace (Fintype.card K)) (t : ℕ)
    (x : Samples q) (j : Fin m)

def currentRead := Packet.readCurrent ((a.frames s c).currentRows q θ t x)
  ((a.frames s c).field q x) j t (a.anchor s c q θ t x j)

def profile (i : ℕ) :=
  Packet.cellLoss (((a.frames s c).currentRows q θ t x) j).mass
    (a.currentRead s c q θ t x j) b.k b.δ (i*b.k)

def rowLoss := Packet.errors q (a.mark s) ((a.frames s c).field q x) θ t x j
  b.q (a.profile s c q θ b t x j)

def errorAt :=
  ∑ i, if a.current s c q x b.span t i then a.rowLoss s c q θ b t x i else 0

theorem true_tests :
    Packet.tests q (a.mark s) ((a.frames s c).field q x) θ t x j
      (a.anchor s c q θ t x j) b.q b.k b.δ (a.profile s c q θ b t x j) :=
  fun _ _ => Packet.quoted_gap _ _ _ _ _

theorem errorAt_eq (h : a.current s c q x b.span t j) :
    a.errorAt s c q θ b t x = a.rowLoss s c q θ b t x j := by
  rw [errorAt,sum_eq_single j,if_pos h]
  · exact fun i _ hi => if_neg fun d => hi (d.unique h)
  exact fun hi => (hi (mem_univ _)).elim

theorem both_due (h : (a.frames s c).interior q b.span t x) :
    (a.frames s c).due q θ b t x (a.errorAt s c q θ b t x) (a.gain s c q θ b.span t x) := by
  obtain ⟨i,hi⟩ := interior_iff.mp h
  exact hi.due θ b rfl (a.true_tests s c q θ b t x i) (a.errorAt_eq s c q θ b t x i hi).ge

theorem both_costs [Nonempty K] (P : Measure (Samples q)) [IsProbabilityMeasure P]
    (law : Predict.marginals q P) (T : ℕ) :
    (a.frames s c).count q P b.η T ≤
      ∑ θ, (a.frames s c).allocation q b P T
        (a.errorAt s c q θ b) (a.gain s c q θ b.span) := by
  exact (a.frames s c).all_prices q b P T law
    (fun θ t _ x h => a.both_due s c q θ b t x h)

end CutOverlaps.Dictionary.Layout

open MeasureTheory Finset Filter MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary
open Transfer Layout Lags

variable {A K : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] [Fintype K] {p : Process A} (hp : p.Positive)
    {s : A → RatioMark K} (r : ClockRange s) (c : A → Space K)

def projectionBill (θ : K → Fin 3) (b : Frames.Pace (Fintype.card K))
    {n m : ℕ} (pm : 0 < m) (u : Draws.Space n m) :=
  let a := Divide.layout u pm
  (a.frames s c).invoice (a.laws hp) b (a.joint hp) (r.horizon (8*n*m))
    (a.errorAt s c (a.laws hp) θ b)

/-- A fixed gap is chosen before the tolerance. A single minimum
packet size then works independently of the other parameters.
The starting spelling scale may depend on the entire packet. -/
def SmallProjection (δ : ℝ) :=
  ∀ γ : ℝ, 0 < γ → ∀ᶠ k : ℕ in atTop, ∀ b : Frames.Pace (Fintype.card K),
    b.k = k → b.δ = δ → ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, ∀ pm : 0 < m,
    ∀ u : Draws.Space n m, ∀ θ : K → Fin 3,
    projectionBill hp r c θ b pm u ≤ γ*b.k*b.q*(m*(n:ℝ))

end CutOverlaps.Dictionary
