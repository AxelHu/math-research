import CutOverlaps.Filled
import CutOverlaps.Chain
import CutOverlaps.Center

/-! The one-level charge with the true report entropy, every
target at its own position, and the exterior-conditioned surprise
at the origin. Auxiliary reports may remember full preceding
products instead of just their current labels. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] {n : ℕ} {B : ℕ → Type*}

namespace Tower

open Cells

variable (q : Tower A n B) (p : Process A)

def outsideStep (r : ℕ) :=
  Cells.outside p n (q.reading (r+1)) (q.reading r)

def sees (r : ℕ) (j : ℤ) (Y : Cells (Path A)) : Prop :=
  determined n (q.reading r) (Y.pull (shift (-j)) (measurable_shift _))

theorem report_lower {r : ℕ} {j : ℤ} {Y : Cells (Path A)} (h : q.sees r j Y) :
    outsideStep q p r ≤ entropy p.law univ (q.observe (r+1) j) Y := by
  have a : ((q.observe (r+1) j).pull (shift (-j)) (measurable_shift _)) =
      q.reading (r+1) := by
    apply Cells.ext
    intro x
    ext y
    have z : ∀ w : Path A, shift j (shift (-j) w) = w := by
      intro w
      rw [shift_twice,neg_add_cancel]
      funext i
      simp [shift]
    simp only [observe,pull,mem_preimage,z]
  rw [←pull_entropy (shift_preserving p (-j)) (q.observe (r+1) j) Y]
  change outsideStep q p r ≤ entropy p.law univ
    ((q.observe (r+1) j).pull (shift (-j)) (measurable_shift _))
    (Y.pull (shift (-j)) (measurable_shift _))
  rw [a]
  exact dominated_by_target p (q.reading (r+1)) (fun _ _ e => congrArg (q.label r) e) h

structure Reports (q : Tower A n B) (r s k : ℕ) where
  tree : Cells (Path A)
  history : ℕ → Cells (Path A)
  coarse : ∀ i < k, (history i).refines (q.observe r ((i:ℤ)*s))
  past : ∀ i < k, (history (i+1)).refines (history i)
  fine : ∀ i < k, (history (i+1)).refines (q.observe (r+1) ((i:ℤ)*s))
  view : ∀ i < k, q.sees r ((i:ℤ)*s) (history i)

namespace Reports

variable {q} {r s k : ℕ} (R : Reports q r s k)

def ambiguity (D : Set (Path A)) (i : ℕ) :=
  ambiguous D (q.observe (r+1) ((i:ℤ)*s)) ((R.history i).pair R.tree)

theorem measurable (D : Set (Path A)) (i : ℕ) : MeasurableSet (R.ambiguity D i) :=
  ambiguous_measurable _ _ _

def price (p : Process A) (D : Set (Path A)) :=
  entropy p.law D R.tree (R.history 0)

theorem charge_bound (hp : p.Positive) (hk : 0 < k)
    {D : Set (Path A)} (hD : MeasurableSet D) :
    q.outsideStep p r ≤ (1 + R.price p D)/(k:ℝ) +
      charge p s k Dᶜ (R.ambiguity D) (q.increment p r) := by
  let X := fun i : ℕ => q.observe (r+1) ((i:ℤ)*s)
  let C := fun i : ℕ => q.observe r ((i:ℤ)*s)
  have pos : ∀ i < k, ∀ x, 0 ≤ score p.law univ (X i) (C i) x := by
    intro i _ x
    rw [show score p.law univ (X i) (C i) x = _ from q.observed_score p hp r ((i:ℤ)*s) x]
    exact q.increment_nonneg p _ _
  have b := chain p.law k hD R.tree X C R.history (R.ambiguity D)
    (fun i _ => R.measurable D i) R.coarse R.past R.fine (fun _ _ => own_decoder _ _ _) pos
  have a : (k:ℝ) * q.outsideStep p r ≤
      ∑ i ∈ Finset.range k, entropy p.law univ (X i) (R.history i) := by
    calc
      _ = ∑ _ ∈ Finset.range k, q.outsideStep p r := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => q.report_lower p (R.view i (Finset.mem_range.mp hi))
  unfold X C at b
  simp only [probReal_univ,q.observed_score p hp] at b
  rw [charge,←add_div,le_div_iff₀ (by positivity : 0 < (k:ℝ)),mul_comm]
  exact a.trans b

end Reports
end Tower
end CutOverlaps
