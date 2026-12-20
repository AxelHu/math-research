import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Representatives of connected components at a prescribed radius

The label type is the target type itself. No factor exponential in the
number of targets occurs in the collision bound when applied to these labels.
-/

noncomputable section

namespace DistinctPressure.Scale

open SimpleGraph Filter
open scoped Topology

variable {X : Type*} [MetricSpace X] {x y : X} {d d' : ℝ}

def proximity (d : ℝ) : SimpleGraph X where
  Adj x y := x ≠ y ∧ dist x y ≤ d
  symm := fun x y h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def label (d : ℝ) (x : X) : X :=
  ((proximity d).connectedComponentMk x).out

theorem label_spec (d : ℝ) (x : X) :
    (proximity d).connectedComponentMk (label d x) =
    (proximity d).connectedComponentMk x :=
  ((proximity d).connectedComponentMk x).out_eq

theorem label_eq : label d x = label d y ↔ (proximity d).Reachable x y := by
  constructor
  · intro h
    apply ConnectedComponent.exact
    rw [← label_spec d x, ← label_spec d y, h]
  intro h
  rw [label, label, ConnectedComponent.sound h]

theorem close_label (h : dist x y ≤ d) : label d x = label d y := by
  by_cases hxy : x = y
  · rw [hxy]
  exact label_eq.mpr (Adj.reachable (G := proximity d) ⟨hxy, h⟩)

theorem parent_label (h : d ≤ d') (x : X) :
    label d' x = label d' (label d x) := by
  have hg : proximity d ≤ (proximity d' : SimpleGraph X) := fun _ _ he =>
    ⟨he.1, he.2.trans h⟩
  exact label_eq.mpr ((ConnectedComponent.exact (label_spec d x).symm).mono hg)

theorem walk_estimate (p : (proximity d).Walk x y) :
    dist x y ≤ p.length * d := by
  induction p with
  | nil => simp
  | @cons x y z h p ih =>
    have he : dist x y ≤ d := h.2
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    exact (dist_triangle x y z).trans (by linarith only [he, ih])

variable [Fintype X]

theorem label_diameter (hd : 0 ≤ d) (h : label d x = label d y) :
    dist x y ≤ Fintype.card X * d := by
  obtain ⟨p, hp⟩ := (label_eq.mp h).exists_isPath
  exact (walk_estimate p).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp.length_lt.le) hd)

/-- No uniform bound is needed for how late the last split occurs. -/
theorem labels_eventually_exact {δ : ℝ → ℝ} (hd : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ t in atTop, Function.Injective (label (X := X) (δ t)) := by
  have hempty : ∀ᶠ t in atTop, ∀ x y : X, ¬(proximity (δ t)).Adj x y := by
    apply eventually_all.mpr
    intro x
    apply eventually_all.mpr
    intro y
    by_cases he : x = y
    · exact Eventually.of_forall fun _ h => h.1 he
    filter_upwards [hd.eventually (gt_mem_nhds (dist_pos.mpr he))] with t ht
    exact fun h => not_le.mpr ht h.2
  filter_upwards [hempty] with t ht
  intro a b hab
  obtain ⟨p⟩ := label_eq.mp hab
  cases p with
  | nil => rfl
  | cons h _ => exact False.elim (ht _ _ h)

end DistinctPressure.Scale
