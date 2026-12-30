module

public import PriceGrid.Cuts
public import PriceGrid.Sweep
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A concrete box of translates

The origin box has side n; the check box has side n+1. The larger box
also keeps cells that have only exterior ports. This makes the number
of ports explicit without changing either the recurrence or the moments.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Filter Topology

abbrev Box (J : Type) (n : ℕ) := J → Fin n

variable {J : Type} (n : ℕ)

/-- The j-th coordinate receives the increment one, all others stay put. -/
def lattice (J : Type) (n : ℕ) : Layout J (Box J n) (Box J (n+1)) :=
  fun j => {
    toFun := fun x i => if i = j then (x i).succ else (x i).castSucc
    inj' := by
      intro x y h
      funext i
      have hi := congrFun h i
      by_cases he : i = j <;> simpa [he] using hi
  }

variable [Fintype J]

/-- Scalar projection of the physical placement of a lattice site. -/
def level (w : J → ℝ) (x : Box J n) : ℝ :=
  ∑ j, (x j).val * w j

theorem level_shift (w : J → ℝ) (j : J) (x : Box J n) :
    level (n+1) w (lattice J n j x) = level n w x + w j := by
  have hh (i : J) :
      ((lattice J n j x i).val : ℝ) * w i =
        (x i).val * w i + if i = j then w i else 0 := by
    by_cases h : i = j <;> simp [lattice, h, add_mul]
  unfold level
  simp only [hh, Finset.sum_add_distrib, Fintype.sum_ite_eq']

theorem lattice_ordered (w : J → ℝ) :
    Ordered (lattice J n) w (level (n+1) w) := by
  intro o i j h
  rw [level_shift, level_shift]
  exact add_lt_add_right h _

theorem card_box (J : Type) [Fintype J] (n : ℕ) :
    Fintype.card (Box J n) = n ^ Fintype.card J := by
  simp only [Box, Fintype.card_fun, Fintype.card_fin]

/-- Number of external copies of each column. -/
def excess (J : Type) [Fintype J] (n : ℕ) :=
  (n+1) ^ Fintype.card J - n ^ Fintype.card J

theorem lattice_outer (j : J) :
    Fintype.card (Outer (lattice J n) j) = excess J n := by
  have he := card_outer (lattice J n) j
  rw [card_box, card_box] at he
  convert he using 2
  congr 1

theorem vanishing_boundary (J : Type) [Fintype J] :
    Tendsto (fun n => (excess J n : ℝ) / (Fintype.card (Box J n) : ℝ)) atTop (𝓝 0) := by
  have he : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) ^ Fintype.card J - 1) atTop (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_atTop_nhds_zero_nat).pow (Fintype.card J)
    simpa using h.sub (tendsto_const_nhds (x := (1 : ℝ)))
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [excess, card_box, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_succ n) _),
    sub_div, div_self (Nat.cast_ne_zero.mpr (pow_pos hn _).ne'),
    Nat.cast_pow, Nat.cast_pow, ← div_pow, Nat.cast_succ, add_div, div_self h]

variable {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Fintype (A j)]
variable (C : AddSubgroup ((j : J) → A j)) (P : ∀ j, Port (A j))

theorem lattice_card (w : J → ℝ) (hw : Function.Injective w)
    (h : Box J (n+1) → AddChar C ℂ) :
    Fintype.card (external (lattice J n) C P h) = alphabetIndex C ^ excess J n := by
  have he := card_external _ C w P h hw (lattice_ordered n w)
  rw [card_box, card_box] at he
  convert he using 2
  congr 1

/-- The support and the syndrome are fixed while the direction varies. -/
theorem lattice_digits (h : Box J (n+1) → AddChar C ℂ) (w : J → ℝ)
    (hw : Function.Injective w) :
    Function.Bijective (fun y : external (lattice J n) C P h =>
      boundaryDigits (lattice J n) C w y.val) :=
  boundary_bijective _ C w P h hw (lattice_ordered n w)

include P in
theorem lattice_moment (w : J → ℝ) (hw : Function.Injective w) :
    freeMoment (lattice J n) C w (level (n+1) w) +
      freeMoment (lattice J n) C (-w) (-level (n+1) w) =
    (n : ℝ) ^ Fintype.card J * (codeMoment C w + codeMoment C (-w)) := by
  rw [paired_moment _ C w P hw (level n w) _ (level_shift n w),
    card_box, Nat.cast_pow]

end PhasePrices.Grid
