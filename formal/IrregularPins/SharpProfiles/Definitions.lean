import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Pairwise
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed

/-! The numerical problem on real profiles. Only the charged intervals have to be disjoint. -/

noncomputable section
open Set Filter
open scoped Classical

namespace SharpProfiles

/-- All parameters may be real here. -/
structure Parameters (d h q t : ℝ) : Prop where
  two : 2 ≤ h
  dim : h ≤ d
  pos : 0 < q
  quota : q ≤ h-1
  floor : q ≤ t
  cap : t ≤ d

def alpha (h : ℝ) := (h-1)/h

/-- The two slope bounds on ordered points express monotonicity and the
Lipschitz condition on [0,1]. No conditions are imposed outside the interval. -/
structure Profile (d t : ℝ) (f : ℝ → ℝ) : Prop where
  zero : f 0 = 0
  floor : ∀ x ∈ Icc (0:ℝ) 1, t*x ≤ f x
  mono : MonotoneOn f (Icc (0:ℝ) 1)
  slope : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ 1 → f y - f x ≤ d*(y-x)

def debt (f : ℝ → ℝ) (q x : ℝ) := f x - q*x

def L (f : ℝ → ℝ) (p c b : ℝ) :=
  sInf ((fun u => f u - f c + p*(b-u)) '' Icc c b)

def M (f : ℝ → ℝ) (h q c b : ℝ) :=
  max (L f q c b) (max (alpha h * (f b-f c)) (f b-f c-(b-c)))

structure Ticket where
  c : ℝ
  a : ℝ
  b : ℝ

structure Valid (x : ℝ) (z : Ticket) : Prop where
  left : 0 ≤ z.c
  anchor : z.c ≤ z.a
  length : z.a < z.b
  right : z.b ≤ x
  room : 2*z.b ≤ 1+z.c

def apart (z w : Ticket) : Prop := z.b ≤ w.a ∨ w.b ≤ z.a

structure Plan (x : ℝ) (l : List Ticket) : Prop where
  valid : ∀ z ∈ l, Valid x z
  separate : l.Pairwise apart

def price (f : ℝ → ℝ) (d h q : ℝ) (z : Ticket) :=
  M f h q z.c z.b - L f (d-1) z.c z.a

def scores (f : ℝ → ℝ) (d h q x : ℝ) : Set ℝ :=
  {v | ∃ l : List Ticket, Plan x l ∧ (l.map (price f d h q)).sum = v}

def earn (f : ℝ → ℝ) (d h q x : ℝ) := sSup (scores f d h q x)

def T (f : ℝ → ℝ) (d h q : ℝ) := earn f d h q 1

def firstTerm (h q t : ℝ) := ((h-1)*t+q)/(h+1)

def sharp (h q t : ℝ) := max (firstTerm h q t) (max (alpha h*t) (t-1))

variable {d h q t : ℝ} {f : ℝ → ℝ}

theorem Parameters.hpos (P : Parameters d h q t) : 0 < h := by linarith [P.two]

theorem Parameters.dpos (P : Parameters d h q t) : 0 < d := P.hpos.trans_le P.dim

theorem Parameters.alpha_pos (P : Parameters d h q t) : 0 < alpha h :=
  div_pos (by linarith [P.two]) P.hpos

theorem Parameters.alpha_lt (P : Parameters d h q t) : alpha h < 1 := by
  rw [alpha,div_lt_iff₀ P.hpos]
  linarith

theorem Profile.cont (F : Profile d t f) : ContinuousOn f (Icc (0:ℝ) 1) := by
  have h {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x ≤ y) :
      dist (f x) (f y) ≤ max d 0 * dist x y := by
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (F.mono hx hy hxy)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact (F.slope hx.1 hxy hy.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hxy))
  apply (LipschitzOnWith.of_dist_le_mul (K:=⟨max d 0,le_max_right _ _⟩) ?_).continuousOn
  intro x hx y hy
  rcases le_total x y with hxy|hyx
  · exact h hx hy hxy
  · rw [dist_comm,dist_comm x y]
    exact h hy hx hyx

theorem Profile.debt_cont (F : Profile d t f) (q : ℝ) : ContinuousOn (debt f q) (Icc (0:ℝ) 1) :=
  F.cont.sub (continuousOn_const.mul continuousOn_id)

end SharpProfiles
