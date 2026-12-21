import CutOverlaps.Removal
import Mathlib.Analysis.Subadditive

/-! Exact products in any monoid. The first symbol is the
leftmost factor. Equal products, including products from distinct
spellings, belong to the same entropy cell. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps
open Cells

variable {A M : Type*} [Monoid M] (f : A → M)

def multiply : ℕ → Path A → M
  | 0, _ => 1
  | n+1, x => multiply n x * f (x n)

theorem multiply_add (m n : ℕ) (x : Path A) :
    multiply f (m+n) x = multiply f m x * multiply f n (shift m x) := by
  induction n with
  | zero => simp [multiply]
  | succ n ih =>
    rw [Nat.add_succ,multiply,ih,multiply,mul_assoc]
    simp [shift,add_comm]

theorem multiply_depends (n : ℕ) : Depends n (multiply f n) := by
  intro x y e
  induction n with
  | zero => rfl
  | succ n ih =>
    have a : x n = y n := by simpa [block] using congrFun e (Fin.last n)
    rw [multiply,multiply,ih (shorter_prefix (Nat.le_succ n) e),a]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]

def productLabel (n : ℕ) : Cells (Path A) :=
  let g := fun w : Word A n => multiply f n (extend w)
  byLabel (fun x => g (block 0 n x)) (fun z => prefix_measurable (fun w => g w = z))
    ((finite_range g).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

theorem product_eq (n : ℕ) (x y : Path A) :
    y ∈ (productLabel f n).atPoint x ↔ multiply f n y = multiply f n x := by
  have e : ∀ z : Path A, multiply f n (extend (block 0 n z)) = multiply f n z :=
    fun z => multiply_depends f n (read_extend (block 0 n z))
  change multiply f n (extend (block 0 n y)) = multiply f n (extend (block 0 n x)) ↔ _
  rw [e,e]

theorem product_concat (m n : ℕ) :
    ((productLabel f m).pair
      ((productLabel f n).pull (shift m) (measurable_shift _))).refines
        (productLabel f (m+n)) := by
  intro x y h
  have u := (product_eq f m x y).mp h.1
  have v := (product_eq f n (shift m x) (shift m y)).mp h.2
  apply (product_eq f (m+n) x y).mpr
  rw [multiply_add,multiply_add,u,v]

variable (p : Process A)

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem entropy_shift (P : Cells (Path A)) (j : ℤ) :
    entropyOf p (P.pull (shift j) (measurable_shift _)) = entropyOf p P := by
  have e : (trivialCells A).pull (shift j) (measurable_shift _) = trivialCells A :=
    Cells.ext (fun _ => rfl)
  have a := pull_entropy (shift_preserving p j) P (trivialCells A)
  change entropy p.law univ (P.pull (shift j) (measurable_shift _))
    ((trivialCells A).pull (shift j) (measurable_shift _)) = _ at a
  rwa [e] at a

omit [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem entropy_two {X Y Z : Cells (Path A)} (h : (X.pair Y).refines Z) :
    entropyOf p Z ≤ entropyOf p X + entropyOf p Y := by
  have e : (X.pair Y).pair Z = X.pair Y :=
    Cells.ext fun x => inter_eq_left.mpr (h x)
  have z : entropy p.law univ Z (X.pair Y) = 0 := by
    simp only [entropy,score,e,sub_self,integral_zero]
  have a := swap_cost p Z X
  have b := balance p.law univ Z X Y
  have c := conditional_le p Y X
  have u := entropy_nonneg p.law MeasurableSet.univ X Z
  have v := entropy_nonneg p.law MeasurableSet.univ Y (X.pair Z)
  linarith only [a,b,c,u,v,z]

theorem subadditive : Subadditive (fun n => entropyOf p (productLabel f n)) := by
  intro m n
  exact (entropy_two p (product_concat f m n)).trans_eq
    (congrArg (entropyOf p (productLabel f m) + ·) (entropy_shift p (productLabel f n) m))

def rateOf := (subadditive f p).lim

theorem rate_limit :
    Tendsto (fun n : ℕ => entropyOf p (productLabel f n) / (n:ℝ)) atTop (𝓝 (rateOf f p)) := by
  apply (subadditive f p).tendsto_lim
  refine ⟨0,?_⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (entropy_nonneg p.law MeasurableSet.univ _ _) (by positivity)

end CutOverlaps
