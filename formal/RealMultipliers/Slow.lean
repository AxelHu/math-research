import RealMultipliers.ScoreGain
import RealMultipliers.SpeedForcing

/-! Replace F by R ∘ F. This three-letter family has a uniform derivative
cap on the disk. Expansion allows its multipliers to be read in the
original alphabet without changing any of the word statistics under study. -/

noncomputable section
open Filter Topology
namespace RealMultipliers.Example.Slow
open Letter Blocks

def code : Letter → List Letter
  | R => [R]
  | G => [G]
  | F => [R,F]

def system (r b c : ℝ) (i : Letter) : ℂ → ℂ := word (maps r b c) (code i)

def expand (w : List Letter) : List Letter := w.flatMap code

variable {r b c : ℝ}

theorem code_nonempty (i : Letter) : code i ≠ [] := by cases i <;> simp [code]

theorem expand_nonempty {w : List Letter} (hw : w ≠ []) : expand w ≠ [] := by
  cases w with
  | nil => contradiction
  | cons i w => simp [expand, code_nonempty]

@[simp] theorem expand_append (u v : List Letter) :
    expand (u ++ v) = expand u ++ expand v := List.flatMap_append

@[simp] theorem expand_guard (k : ℕ) :
    expand (List.replicate k R) = List.replicate k R := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change R :: expand (List.replicate k R) = _
    rw [ih]

@[simp] theorem expand_copies (w : List Letter) (n : ℕ) :
    expand (copies w n) = copies (expand w) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, copies, expand_append, ih]

theorem word_expand (r b c : ℝ) (w : List Letter) :
    word (system r b c) w = word (maps r b c) (expand w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change system r b c i ∘ word (system r b c) w =
      word (maps r b c) (code i ++ expand w)
    rw [ih, word_append]
    rfl

variable (A : Parameters r b c)
include A

theorem family : Family disk (system r b c) := by
  refine ⟨disk_domain, fun i => A.family.embeds _ (code_nonempty i), ?_⟩
  intro p _
  by_cases h : system r b c R p = p
  · refine ⟨G, ?_⟩
    change (r:ℂ)*p + c ≠ p
    rw [show (r:ℂ)*p = p from h]
    simp [A.second.ne']
  · exact ⟨R,h⟩

theorem real : AllReal disk (system r b c) := by
  intro w hw z hz hf
  rw [word_expand] at hf ⊢
  exact A.real _ (expand_nonempty hw) z hz hf

theorem derivative_R (z : ℂ) : ‖deriv (system r b c R) z‖ = r := by
  have h := ((hasDerivAt_id z).const_mul (r:ℂ)).deriv
  simpa [system, code, word, maps, abs_of_pos A.pos] using congrArg norm h

theorem derivative_F {z : ℂ} (hz : z ∈ disk) :
    ‖deriv (system r b c F) z‖ = r^2 / ‖(1:ℂ) + b*z‖^2 := by
  have d := ((hasDerivAt_id z).const_mul (r:ℂ)).div
    (((hasDerivAt_id z).const_mul (b:ℂ)).const_add (1:ℂ)) (A.denominator_ne hz)
  have he : HasDerivAt (system r b c F) ((r:ℂ)^2/(1+b*z)^2) z := by
    convert d.const_mul (r:ℂ) using 1
    simp only [id_eq]
    ring
  rw [he.deriv, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos A.pos]

theorem cap (h : r ≤ (1-b)^2) : LocalCap disk (system r b c) r := by
  intro i z hz
  filter_upwards [disk_domain.op.eventually_mem ((family A).core_subset hz)] with y hy
  cases i with
  | R => exact (derivative_R A y).le
  | G =>
    have hG := (((hasDerivAt_id y).const_mul (r:ℂ)).add_const (c:ℂ)).deriv
    exact le_of_eq (by simpa [system, code, word, maps, abs_of_pos A.pos] using congrArg norm hG)
  | F =>
    rw [derivative_F A hy, div_le_iff₀ (pow_pos (norm_pos_iff.mpr (A.denominator_ne hy)) _),
      pow_two r]
    apply mul_le_mul_of_nonneg_left _ A.pos.le
    exact h.trans (pow_le_pow_left₀ (by linarith [A.left, A.pos]) (A.denom hy) 2)

theorem critical (h : r ≤ (1-b)^2) : Critical disk (system r b c) (-Real.log r) :=
  (family A).local_critical A.pos A.small (cap A h) R (show (0:ℂ) ∈ disk by simp)
    (Eventually.of_forall fun y => (derivative_R A y).le) (derivative_R A 0)

end RealMultipliers.Example.Slow
