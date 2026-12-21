import EntropyIncrements.IntegralComparison

/-!
# Interval estimate with all endpoints
-/

open Finset Filter Real
open scoped Topology
noncomputable section

namespace EntropyIncrements

theorem odds_reflect {x y : ℝ} (hx : x < 1) (hy : y < 1) (h : odds x ≤ odds y) :
    x ≤ y := by
  rw [odds,odds,div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr hy)] at h
  linarith only [h]

namespace Profile

variable {m n h : ℝ} (A : Profile m)

theorem dominated_by (E : Envelope h A.f) (hh : 0 ≤ h) (t : ℝ) :
    A.f t ≤ E.g t := by
  apply odds_reflect (A.lt_one _) (E.unit _).2
  simpa only [tent,sub_zero,min_eq_left hh,mul_zero,exp_zero,one_mul,add_zero] using
    E.bound t 0 ⟨le_rfl,hh⟩

/-- Interval estimate for any primitive of the envelope. The
degenerate cases are part of the statement. -/
theorem interval (E : Envelope h A.f) (V : Primitive E.g n) (hh : 0 ≤ h) :
    log (1+exp h*(exp m-1)) ≤ n ∧
      (0 < h → 0 < m → Differentiable ℝ A.M →
        log (1+exp h*(exp m-1)) < n) := by
  refine ⟨?_,fun hp hm => (A.expanded E V hp hm).2⟩
  rcases hh.eq_or_lt with he|hp
  · subst h
    rw [exp_zero,one_mul,add_sub_cancel,log_exp]
    exact A.primitive.le V (A.dominated_by E le_rfl)
  rcases A.terminal.eq_or_lt with he|hm
  · rw [← he,exp_zero,sub_self,mul_zero,add_zero,log_one]
    exact V.nonneg (fun t => (E.unit t).1)
  exact (A.expanded E V hp hm).1

end Profile
end EntropyIncrements
