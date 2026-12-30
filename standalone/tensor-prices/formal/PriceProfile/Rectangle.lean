module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-!
# Iterated interval integration of a mixed derivative

The lower and upper endpoint vectors are parameters. Updating a point
never changes either endpoint vector. The derivative data are a finite
chain of ordinary one-variable derivatives, each continuous along its
own coordinate. No interchange of derivatives or integrals is used.
-/

namespace PhasePrices.Profile

open Function MeasureTheory

abbrev Point (ι : Type*) := ι → ℝ
abbrev FieldOn (ι : Type*) := Point ι → ℝ

variable {ι : Type*} [DecidableEq ι]

/-- The first coordinate in the list is the outermost integral. -/
def rectangle (a b : Point ι) : List ι → FieldOn ι → FieldOn ι
  | [], G, x => G x
  | i :: L, G, x => ∫ t in a i..b i, rectangle a b L G (update x i t)

/-- Upper minus lower differences along the same list of coordinates. -/
def boundary (a b : Point ι) : List ι → FieldOn ι → FieldOn ι
  | [], F, x => F x
  | i :: L, F, x =>
    boundary a b L F (update x i (b i)) - boundary a b L F (update x i (a i))

/-- Ordinary derivative along coordinate i, at all base points. -/
structure Along (i : ι) (F G : FieldOn ι) : Prop where
  deriv (x : Point ι) (t : ℝ) :
    HasDerivAt (fun u => F (update x i u)) (G (update x i t)) t
  continuous (x : Point ι) : Continuous (fun u => G (update x i u))

/-- Each step of the finite chain differentiates in the next coordinate. -/
def Mixed : List ι → FieldOn ι → FieldOn ι → Prop
  | [], F, G => F = G
  | i :: L, F, G => ∃ H, Along i F H ∧ Mixed L H G

variable {i j : ι} {F G H J : FieldOn ι}

theorem Along.integral (h : Along i F G) (x : Point ι) (a b : ℝ) :
    (∫ t in a..b, G (update x i t)) = F (update x i b) - F (update x i a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => F (update x i t)) (fun t _ => h.deriv x t)
    ((h.continuous x).intervalIntegrable a b)

theorem Along.sub (h : Along i F G) (k : Along i H J) :
    Along i (fun x => F x - H x) (fun x => G x - J x) where
  deriv x t := (h.deriv x t).sub (k.deriv x t)
  continuous x := (h.continuous x).sub (k.continuous x)

/-- Pinning a distinct coordinate commutes with differentiation. -/
theorem Along.pin (h : Along i F G) (hij : i ≠ j) (r : ℝ) :
    Along i (fun x => F (update x j r)) (fun x => G (update x j r)) where
  deriv x t := by
    simp only [update_comm hij]
    exact h.deriv (update x j r) t
  continuous x := by
    simp only [update_comm hij]
    exact h.continuous (update x j r)

theorem Along.differences (h : Along i F G) (a b : Point ι) {L : List ι} (hi : i ∉ L) :
    Along i (boundary a b L F) (boundary a b L G) := by
  induction L with
  | nil => exact h
  | cons j L ih =>
    have hn : i ≠ j ∧ i ∉ L := by simpa only [List.mem_cons,not_or] using hi
    have ht := ih hn.2
    exact (ht.pin hn.1 (b j)).sub (ht.pin hn.1 (a j))

/-- The multivariate rectangular formula obtained solely by iterating
the one-dimensional fundamental theorem of calculus. -/
theorem Mixed.integral {L : List ι} (h : Mixed L F G) (hn : L.Nodup) (a b : Point ι) :
    rectangle a b L G = boundary a b L F := by
  induction L generalizing F with
  | nil => exact (show F = G from h).symm
  | cons i L ih =>
    obtain ⟨H,hH,hG⟩ := h
    obtain ⟨hi,hL⟩ := List.nodup_cons.mp hn
    funext x
    rw [rectangle,ih hG hL,(hH.differences a b hi).integral,boundary]

theorem rectangle_mul (a b : Point ι) (L : List ι) (r : ℝ) (G : FieldOn ι) (x : Point ι) :
    rectangle a b L (fun z => r * G z) x = r * rectangle a b L G x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih => simp only [rectangle,ih,intervalIntegral.integral_const_mul]

end PhasePrices.Profile
