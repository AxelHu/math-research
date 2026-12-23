import DistinctPressure.CollisionSum
import CutOverlaps.ClusterScale

/-! Two independent conditional draws from a report cell.
The finite source is represented on its positive support. Zero weights
of the independent guard are allowed throughout. -/

noncomputable section
open Finset Real DistinctPressure.CollisionSum
open scoped Classical
namespace CutOverlaps.History.Posterior
open Components

variable {X C V G Z I A : Type*} [Fintype X] [Fintype G]
    {p : X → ℝ} {q : G → ℝ} {c : X → C} {z : G → X → Z}

def draw (p : X → ℝ) (v : X → V) (x y : X) :=
  if v y = v x then p x * p y / mass p v x else 0

def joint (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) (g : G) (x y : X) :=
  q g * draw p (z g) x y

def pair (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) (x y : X) :=
  ∑ g, joint p q z g x y

def mean (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) (f : G → X → X → ℝ) :=
  ∑ x, ∑ y, ∑ g, joint p q z g x y * f g x y

def withCoarse (c : X → C) (z : G → X → Z) (g : G) (x : X) := (c x,z g x)

def score (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) (g : G) (x y : X) :=
  log (joint p q z g x y) - log (q g) - log (pair p q z x y)

/-- G is independent of the shared coarse label. The pair determines
this label, so its mutual information with G is also the conditional
mutual information given that label. The denominator converts to bits. -/
def information (p : X → ℝ) (q : G → ℝ) (z : G → X → Z) :=
  mean p q z (score p q z) / log 2

variable (hp : ∀ x, 0 < p x) (hq : ∀ g, 0 ≤ q g)
    (one : ∑ x, p x = 1) (unit : ∑ g, q g = 1)

include hp

theorem draw_nonneg (v : X → V) (x y : X) : 0 ≤ draw p v x y :=
  ite_nonneg (div_nonneg (mul_nonneg (hp x).le (hp y).le) (mass_pos hp v x).le) le_rfl

theorem draws (v : X → V) (x : X) : ∑ y, draw p v x y = p x := by
  unfold draw
  rw [←sum_filter,←sum_div,←mul_sum]
  exact mul_div_cancel_right₀ _ (mass_pos hp v x).ne'

omit hp in
theorem commute (v : X → V) (x y : X) : draw p v x y = draw p v y x := by
  by_cases eq : v y = v x
  · rw [draw,draw,if_pos eq,if_pos eq.symm,mul_comm]
    simp only [mass,eq]
  · simp only [draw,if_neg eq,if_neg (Ne.symm eq)]

include hq

omit [Fintype G] in
theorem nonneg (z : G → X → Z) (g : G) (x y : X) : 0 ≤ joint p q z g x y :=
  mul_nonneg (hq g) (draw_nonneg hp _ _ _)

theorem supported {g : G} {x y : X} (pos : 0 < joint p q z g x y) :
    z g y = z g x ∧ 0 < q g ∧ 0 < pair p q z x y := by
  refine ⟨?_,pos_of_mul_pos_left pos (draw_nonneg hp _ _ _),
    pos.trans_le (single_le_sum (fun i _ => nonneg hp hq z i x y) (mem_univ g))⟩
  by_contra ne
  simp only [joint,draw,if_neg ne,mul_zero,lt_self_iff_false] at pos

end CutOverlaps.History.Posterior
