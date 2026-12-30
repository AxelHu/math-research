module
public import SquareRepair.Schedule
public import SquareRepair.Slots

/-!
# Simultaneous transport at all scales

The input may be non-injective and affine. A tested observation in the
output law uses one original slot. In the comparison law it is an offset
plus a sum of independent contributions from the original input slots.
-/

@[expose] public section

namespace PhasePrices.SquareRepair
noncomputable section
open Finset Module

open scoped Classical

variable {K R C I J : Type*} [Field K] [DecidableEq K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] {X : I → Type*} {Y : J → Type*}
  [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)]

/-- A pair of probability laws and a possibly redundant family of scalar
observations. The matrix is computed from these data below. -/
structure Experiment (K R C : Type*) [Field K] [DecidableEq K]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (X : I → Type*) (Y : J → Type*) [∀ i, Fintype (X i)] [∀ j, Fintype (Y j)] where
  row : R → I
  col : C → J
  P : (i : I) → X i → ℝ
  Q : (j : J) → Y j → ℝ
  law : ((i : I) → X i) → ℝ
  obs : (r : R) → X (row r) → K
  addend : (j : J) → Y j → R → K
  offset : R → K
  target : R → K
  u : (c : C) → Y (col c)
  v : (c : C) → Y (col c)
  error : R → ℝ
  size : C → ℝ
  p_nn : ∀ i x, 0 ≤ P i x
  p_one : ∀ i, ∑ x, P i x = 1
  q_nn : ∀ j y, 0 ≤ Q j y
  q_one : ∀ j, ∑ y, Q j y = 1
  law_nn : ∀ x, 0 ≤ law x
  push : ∀ F : (R → K) → ℝ,
    (∑ x, law x * F (fun r => obs r (x (row r)))) =
    ∑ y : (j : J) → Y j, massAt Q y * F (offset + ∑ j, addend j (y j))
  err : ∀ r, (∑ x, if obs r x ≠ target r then P (row r) x else 0) ≤ error r
  size_nn : ∀ c, 0 ≤ size c
  hu : ∀ c, size c ≤ Q (col c) (u c)
  hv : ∀ c, size c ≤ Q (col c) (v c)
  distinct : ∀ c, u c ≠ v c

namespace Experiment

variable (E : Experiment K R C X Y)

def matrix : Matrix R C K := Matrix.of fun r c =>
  E.addend (E.col c) (E.v c) r - E.addend (E.col c) (E.u c) r

def overlap := affinity (massAt E.P) E.law

lemma error_nn (r : R) : 0 ≤ E.error r := by
  refine le_trans (sum_nonneg fun x _ => ?_) (E.err r)
  split
  · exact E.p_nn _ _
  · exact le_rfl

lemma size_le (c : C) : E.size c ≤ 2 := by
  have h := single_le_sum (f := E.Q (E.col c))
    (fun x _ => E.q_nn _ x) (mem_univ (E.u c))
  rw [E.q_one] at h
  exact (E.hu c).trans (h.trans (by norm_num))

variable (S : Finset (R × C))

def pulled (j : J) (y : Y j) (r : S) := E.addend j y r.val.1

def slots (m : S) := E.col m.val.2

def rows (m : S) := E.row m.val.1

lemma slope_eq :
    slope (fun m : S => E.pulled S (E.slots S m))
      (fun m => E.u m.val.2) (fun m => E.v m.val.2) = (block E.matrix S).mulVecLin := by
  apply LinearMap.ext
  intro x
  funext t
  change (∑ m : S, x m • (E.pulled S _ (E.v m.val.2) -
    E.pulled S _ (E.u m.val.2))) t = _
  rw [Finset.sum_apply, Matrix.mulVecLin_apply, Matrix.mulVec]
  apply sum_congr rfl
  intro i _
  simp [matrix, block, pulled, mul_comm]

lemma push_selected (F : (S → K) → ℝ) :
    (∑ x, E.law x * F (fun r => E.obs r.val.1 (x (E.rows S r)))) =
    ∑ y : (j : J) → Y j, massAt E.Q y * F ((fun r : S => E.offset r.val.1) +
      ∑ j, E.pulled S j (y j)) := by
  refine (E.push (fun a => F (fun r => a r.val.1))).trans ?_
  refine sum_congr rfl fun y _ => ?_
  congr 2
  funext r
  simp only [Pi.add_apply, Finset.sum_apply, pulled]

lemma comparison_selected (h : Function.Injective (E.slots S)) (F : (S → K) → ℝ) :
    (∑ x, E.law x * F (fun r => E.obs r.val.1 (x (E.rows S r)))) =
    ∑ y : (i : Outside (E.slots S)) → Y i.val,
      (∏ i : Outside (E.slots S), E.Q i (y i)) *
        ∑ z : (m : S) → Y (E.slots S m), (∏ m, E.Q (E.slots S m) (z m)) *
          F (((fun r : S => E.offset r.val.1) +
            ∑ i : Outside (E.slots S), E.pulled S i (y i)) +
            ∑ m, E.pulled S (E.slots S m) (z m)) := by
  rw [E.push_selected]
  exact sum_with_background (E.slots S) h E.Q (E.pulled S) _ _

lemma minor_cost (h : Good E.matrix E.row E.col S) (hZ : 0 < E.overlap) :
    (∑ e ∈ S, (E.size e.2 / 2 - E.error e.1)) ≤ -2 * Real.log E.overlap := by
  classical
  have hr : Function.Injective (E.rows S) :=
    fun x y hxy => Subtype.ext (h.rows x.property y.property hxy)
  have hc : Function.Injective (E.slots S) :=
    fun x y hxy => Subtype.ext (h.cols x.property y.property hxy)
  let L := Outside (E.slots S)
  let B (i : L) := Y i.val
  let V (i : L) := E.Q i.val
  let d (y : (i : L) → B i) :=
    (fun r : S => E.offset r.val.1) + ∑ i : L, E.pulled S i (y i)
  rw [← sum_coe_sort, sum_sub_distrib]
  apply deficit (fun e : S => E.error e.val.1) (fun e : S => E.size e.val.2) hZ
    (fun e => E.error_nn _) (fun e => E.size_le _)
  refine minor_affinity (massAt E.P) E.law
    (fun x (r : S) => E.obs r.val.1 (x (E.rows S r)))
    (fun r => E.target r.val.1) (X := fun m : S => Y (E.slots S m))
    (Y := fun m : S => X (E.rows S m))
    (fun m => E.P (E.rows S m)) (fun r => E.obs r.val.1)
    (fun e => E.error e.val.1)
    (fun m => E.Q (E.slots S m)) (fun m => E.pulled S (E.slots S m))
    (fun m => E.u m.val.2) (fun m => E.v m.val.2) (fun m => E.size m.val.2)
    (massAt V) d
    (massAt_pos _ E.p_nn) E.law_nn
    (fun _ => E.p_nn _) (fun _ => E.p_one _)
    (fun _ => E.q_nn _) (fun _ => E.q_one _)
    (massAt_pos V (fun _ => E.q_nn _)) (massAt_total V (fun _ => E.q_one _))
    ?_ (E.comparison_selected S hc)
    (fun r => E.err _) (fun _ => E.size_nn _) (fun _ => E.hu _)
    (fun _ => E.hv _) (fun _ => E.distinct _) ?_
  · intro F
    exact sum_selected _ hr E.P E.p_one (fun r => E.obs r.val.1) F
  · rw [E.slope_eq]
    exact h.minor

/-- Simultaneous, dimension-sensitive transport of matrix ranks. -/
theorem simultaneous_transport (D : ℕ) (L : List (ℝ × Pool R C))
    (hZ : 0 < E.overlap) (h : Separated L)
    (hn : ∀ z ∈ L, 0 ≤ z.1) (ht : ∀ z ∈ L, z.2.thin E.row E.col D)
    (hp : ∀ z ∈ L, ∀ r ∈ z.2.rows, E.error r ≤ z.1)
    (hs : ∀ z ∈ L, ∀ c ∈ z.2.cols, 4 * z.1 ≤ E.size c) :
    energy E.matrix L ≤ (2 * D + 1 : ℝ) * (4 / 3 * (-2 * Real.log E.overlap)) := by
  obtain ⟨T,hT,he⟩ := weighted_minor E.matrix E.row E.col D
    (fun e => E.size e.2 / 2 - E.error e.1) L h hn ht
    (fun z hz x hx y hy => by dsimp; linarith [hp z hz x hx, hs z hz y hy])
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (E.minor_cost T hT hZ) (by norm_num)) (by positivity))

end Experiment

end
end PhasePrices.SquareRepair
