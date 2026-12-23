import CutOverlaps.SevenDigits
import Mathlib.Data.Real.Sqrt

noncomputable section
open Set Filter Topology MeasureTheory RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.Seven
open History.Sets

variable {A : Type*}

def code (d : A → Fin 3) : ℕ → Path A → ℕ
  | 0,_ => 0
  | n+1,w => 3 * code d n w + (d (w n)).val

theorem read {d : A → Fin 3} {n : ℕ} {u v : Path A} (h : code d n u = code d n v)
    (j : ℕ) (hj : j < n) : d (u j) = d (v j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [code,code] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with prev|rfl
    · exact ih (by omega) j prev
    exact Fin.ext (by omega)

theorem separate {a b c d : ℕ}
    (h : (a:ℝ)+c*Real.sqrt 2 = b+d*Real.sqrt 2) : a=b ∧ c=d := by
  have e : c = d := by
    by_contra bad
    apply irrational_sqrt_two.ne_rational ((b:ℤ)-a) ((c:ℤ)-d)
    have ne : (c:ℝ) ≠ d := by exact_mod_cast bad
    push_cast
    apply (eq_div_iff (sub_ne_zero.mpr ne)).mpr
    linarith only [h]
  rw [e] at h
  exact ⟨Nat.cast_injective (R := ℝ) (add_right_cancel h),e⟩

def offset (n : ℕ) (w : Path Letters) : ℂ :=
  ⟨code x n w + (code star n w:ℝ)*Real.sqrt 2, code y n w⟩

theorem offset_step (n : ℕ) (w : Path Letters) :
    offset (n+1) w = 3 * offset n w + digit (w n) := by
  apply Complex.ext <;> simp [offset,digit,code]
  ring

theorem decode {n : ℕ} {u v : Path Letters} (h : offset n u = offset n v) :
    block 0 n u = block 0 n v := by
  obtain ⟨a,c⟩ := separate (a := code x n u) (b := code x n v)
    (c := code star n u) (d := code star n v) (congrArg Complex.re h)
  have b : code y n u = code y n v := Nat.cast_injective (R := ℝ) (congrArg Complex.im h)
  funext j
  simp only [block,Nat.cast_zero,zero_add]
  exact label (read a j.val j.isLt) (read b j.val j.isLt) (read c j.val j.isLt)

end CutOverlaps.Seven
