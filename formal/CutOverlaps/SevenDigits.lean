import CutOverlaps.HistorySetsDomain
import Mathlib.Topology.Instances.CantorSet

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

/-- The rectangular alphabet and one additional horizontal digit. -/
abbrev Grid := Fin 3 × Fin 2
abbrev Letters := Option Grid

def x : Letters → Fin 3
  | none => 0
  | some i => i.1

def y : Letters → Fin 3
  | none => 0
  | some i => ⟨2*i.2.val, by omega⟩

def star : Letters → Fin 3
  | none => 1
  | some _ => 0

def digit (i : Letters) : ℂ :=
  ⟨(x i).val + (star i).val * Real.sqrt 2, (y i).val⟩

def f (i : Letters) (z : ℂ) := (z + digit i) / 3

def six (i : Grid) := f (some i)

theorem components (i : Letters) (z : ℂ) :
    (f i z).re = (z.re + (digit i).re)/3 ∧ (f i z).im = (z.im + (digit i).im)/3 := by
  simp [f,div_eq_mul_inv]

theorem label {i j : Letters} (hx : x i = x j) (hy : y i = y j) (hs : star i = star j) :
    i = j := by
  cases i <;> cases j
  · rfl
  · simp [star] at hs
  · simp [star] at hs
  · simp only [x] at hx
    simp only [y,Fin.mk.injEq] at hy
    exact congrArg some (Prod.ext hx (Fin.ext (by omega)))

theorem rect (i : Grid) :
    digit (some i) = ⟨i.1.val,2*(i.2.val:ℝ)⟩ := by
  simp [digit,x,y,star]

theorem star_digit : digit none = ⟨Real.sqrt 2,0⟩ := by simp [digit,x,y,star]

theorem left (i : Letters) : (digit i).re ∈ Icc (0:ℝ) 2 := by
  cases i with
  | none =>
    rw [star_digit]
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have nn := Real.sqrt_nonneg 2
    change 0 ≤ Real.sqrt 2 ∧ Real.sqrt 2 ≤ 2
    exact ⟨nn,by nlinarith⟩
  | some i =>
    rw [rect]
    change (0:ℝ) ≤ i.1.val ∧ (i.1.val:ℝ) ≤ 2
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (show i.1.val ≤ 2 by omega)⟩

theorem right (i : Letters) : (digit i).im = 0 ∨ (digit i).im = 2 := by
  cases i with
  | none => exact Or.inl (by rw [star_digit])
  | some i =>
    rw [rect]
    obtain ⟨a,b⟩ := i
    fin_cases b <;> norm_num

end CutOverlaps.Seven
