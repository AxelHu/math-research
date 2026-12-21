import CutOverlaps.PastTerminal
import CutOverlaps.TestScale

/-! A short-word coding criterion. A set of paths is admissible
if, at each prefix, the allowed next blocks have total code weight
at most one. The list can depend on the prefix and the target cell. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Past
open Components Finset
variable {A : Type*} {a : ℕ} (g : Word A a → ℝ)

def bill (m : ℕ) (x : Path A) :=
  ∑ i ∈ range m, g (block (i*a) a x)

def branch (E : Set (Path A)) (m : ℕ) :=
  ∀ i : ℕ, i < m → ∀ x : Path A, ∃ T : Finset (Word A a),
    (∑ w ∈ T, tolerance (g w)) ≤ 1 ∧
    ∀ y ∈ E, block 0 (i*a) y = block 0 (i*a) x → block (i*a) a y ∈ T

theorem bill_equal {m : ℕ} {x y : Path A}
    (e : block 0 (m*a) y = block 0 (m*a) x) : bill g m y = bill g m x := by
  refine sum_congr rfl fun i hi => congrArg g (inside_prefix ?_ e)
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (mem_range.mp hi)

theorem join_blocks {m : ℕ} {x y : Path A}
    (e : block 0 (m*a) y = block 0 (m*a) x)
    (f : block (m*a) a y = block (m*a) a x) :
    block 0 ((m+1)*a) y = block 0 ((m+1)*a) x := by
  rw [Nat.succ_mul]
  funext j
  by_cases h : j.val < m*a
  · exact congrFun e ⟨_,h⟩
  have d := congrFun f ⟨j.val-m*a,by omega⟩
  simp only [block,Nat.cast_zero,zero_add] at d ⊢
  rwa [show (m*a:ℕ)+(↑(j.val-m*a:ℕ):ℤ) = (j.val:ℤ) by omega] at d

variable [MeasurableSpace A] (p : Process A) {E : Set (Path A)} {B : ℝ}

def toll (E : Set (Path A)) (m : ℕ) (B : ℝ) :=
  ∀ x : Path A, p.law.real (E ∩ cylinder 0 (block 0 (m*a) x)) ≤ tolerance (B+bill g m x)

theorem bill_terminal {m : ℕ} (paid : ∀ x ∈ E, B + bill g m x ≤ information p (m*a) x) :
    toll g p E m B := by
  intro x
  rcases (E ∩ cylinder 0 (block 0 (m*a) x)).eq_empty_or_nonempty with z|live
  · rw [z,measureReal_empty]
    exact (tolerance_pos _).le
  obtain ⟨y,hy,eq⟩ := live
  change block 0 (m*a) y = block 0 (m*a) x at eq
  have e := paid y hy
  rw [bill_equal g eq,information,eq] at e
  apply (measureReal_mono Set.inter_subset_right).trans
  rcases (show 0 ≤ wordProb p (block 0 (m*a) x) from measureReal_nonneg).eq_or_lt with h|h
  · exact h.symm.le.trans (tolerance_pos _).le
  exact (Ball.order h (tolerance_pos (B + bill g m x))).mp (by rw [Angles.bits_tolerance]; exact e)

end CutOverlaps.Dictionary.Past
