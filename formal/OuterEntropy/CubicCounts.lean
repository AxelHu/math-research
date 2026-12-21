import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite-volume geometry of moving lattice cubes. -/
namespace OuterEntropy.CubicCounts

open Finset
open scoped BigOperators

/-- The lower corner is included; the upper endpoint is excluded in every coordinate. -/
def cube {d : ℕ} (x : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun i => Ico (x i) (x i + n)

@[simp] theorem mem_cube {d n : ℕ} {x y : Fin d → ℤ} :
    y ∈ cube x n ↔ ∀ i, x i ≤ y i ∧ y i < x i + n := by
  simp [cube, Fintype.mem_piFinset]

theorem card_cube {d : ℕ} (x : Fin d → ℤ) (n : ℕ) :
    (cube x n).card = n ^ d := by
  simp [cube]

/-- The shifted lower corner defines exactly the translate by `b`. -/
theorem mem_translated_cube {d n : ℕ} {x b y : Fin d → ℤ} :
    y ∈ cube (fun i => b i + x i) n ↔ (fun i => y i - b i) ∈ cube x n := by
  rw [mem_cube, mem_cube]
  constructor <;> intro h i <;> have := h i <;> constructor <;> omega

/-- In one dimension, points lost by a shift lie in a strip of width `|b|`.
The strip may extend beyond the cube when the shift exceeds its side. -/
private def strip (x b : ℤ) (n : ℕ) : Finset ℤ :=
  if 0 ≤ b then Ico x (x+b) else Ico (x+b+n) (x+n)

private theorem card_strip (x b : ℤ) (n : ℕ) : (strip x b n).card = b.natAbs := by
  cases b <;> simp [strip, Int.card_Ico]

private theorem mem_strip_of_lost {x b y : ℤ} {n : ℕ}
    (h : x ≤ y ∧ y < x + n) (hb : ¬ (b + x ≤ y ∧ y < b + x + n)) :
    y ∈ strip x b n := by
  unfold strip
  split <;> rw [Finset.mem_Ico] <;> omega

/-- The face indexed by `j` uses the boundary strip in coordinate `j`
and the full cube intervals in all other coordinates. -/
private def face {d : ℕ} (x b : Fin d → ℤ) (n : ℕ) (j : Fin d) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun i => if i = j then strip (x j) (b j) n else Ico (x i) (x i + n))

private theorem card_face {d : ℕ} (x b : Fin d → ℤ) (n : ℕ) (j : Fin d) :
    (face x b n j).card = (b j).natAbs * n ^ (d-1) := by
  let f (i : Fin d) := (if i = j then strip (x j) (b j) n else Ico (x i) (x i + n)).card
  change (Fintype.piFinset _).card = _
  rw [Fintype.card_piFinset]
  change (∏ i, f i) = _
  rw [← Finset.prod_erase_mul univ f (mem_univ j)]
  have he : ∏ i ∈ univ.erase j, f i = n ^ (d-1) := by
    calc
      _ = ∏ _i ∈ univ.erase j, n := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [f, (mem_erase.mp hi).1]
      _ = _ := by simp
  rw [he]
  simp [f, card_strip, Nat.mul_comm]

/-- Union bound over a failed coordinate, uniform in the position and the shift. -/
theorem card_cube_sdiff_translate_le {d : ℕ} (x b : Fin d → ℤ) (n : ℕ) :
    ((cube x n) \ (cube (fun i => b i + x i) n)).card ≤
      (∑ i, (b i).natAbs) * n ^ (d-1) := by
  classical
  have hsub : cube x n \ cube (fun i => b i + x i) n ⊆ univ.biUnion (face x b n) := by
    intro y hy
    obtain ⟨hc, hb⟩ := mem_sdiff.mp hy
    rw [mem_cube] at hc hb
    obtain ⟨j, hj⟩ := Classical.not_forall.mp hb
    apply mem_biUnion.mpr ⟨j, mem_univ _, ?_⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases he : i = j
    · subst i
      simpa using mem_strip_of_lost (hc j) hj
    · simpa [he] using Finset.mem_Ico.mpr (hc i)
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ j, (face x b n j).card := Finset.card_biUnion_le
    _ = _ := by simp [card_face, Finset.sum_mul]

/-- Inclusive ambient box of radius `C*n`. -/
def box (d C n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ => Icc (-((C*n : ℕ) : ℤ)) ((C*n : ℕ) : ℤ)

@[simp] theorem mem_box {d C n : ℕ} {x : Fin d → ℤ} :
    x ∈ box d C n ↔ ∀ i, -((C*n : ℕ) : ℤ) ≤ x i ∧ x i ≤ ((C*n : ℕ) : ℤ) := by
  simp [box, Fintype.mem_piFinset]

theorem card_box (d C n : ℕ) : (box d C n).card = (2*C*n+1)^d := by
  have h : (((C*n : ℕ) : ℤ) + 1 - -((C*n : ℕ) : ℤ)).toNat = 2*C*n+1 := by
    rw [Nat.mul_assoc]
    omega
  simp only [box, Fintype.card_piFinset, Int.card_Icc, h, Finset.prod_const, card_univ,
    Fintype.card_fin]

/-- Candidate corners; the following equivalence removes the explicit ambient filter. -/
noncomputable def fittingStarts (d C n : ℕ) : Finset (Fin d → ℤ) := by
  classical
  exact (box d C n).filter (fun x => cube x n ⊆ box d C n)

theorem mem_fittingStarts {d C n : ℕ} (hn : 1 ≤ n) {x : Fin d → ℤ} :
    x ∈ fittingStarts d C n ↔
    ∀ y : Fin d → ℤ, (∀ i, x i ≤ y i ∧ y i < x i + n) →
      ∀ i, -((C*n : ℕ) : ℤ) ≤ y i ∧ y i ≤ ((C*n : ℕ) : ℤ) := by
  classical
  have hx : x ∈ cube x n := mem_cube.mpr (fun i => ⟨le_rfl, by omega⟩)
  simp only [fittingStarts, Finset.mem_filter]
  constructor
  · intro h y hy
    exact mem_box.mp (h.2 (mem_cube.mpr hy))
  · intro h
    exact ⟨mem_box.mpr (h x (mem_cube.mp hx)), fun _ hy => mem_box.mpr (h _ (mem_cube.mp hy))⟩

theorem card_fittingStarts_le (d C n : ℕ) :
    (fittingStarts d C n).card ≤ (2*C*n+1)^d := by
  classical
  rw [← card_box]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end OuterEntropy.CubicCounts
