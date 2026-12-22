import CutOverlaps.PairPeriodOrder

/-! A non-repeated normalized multiplier has a genuine nonzero
leading coefficient, at a positive integral power of the signed
multiplier of the reference map. -/

noncomputable section
open Set Filter Topology Function
namespace CutOverlaps.Line.Period
open Swap

variable {g P : ℝ → ℝ} {c : ℝ} {x : ℕ → ℝ}
    (q : Linearizer g c) (hc : c ∈ segment) (forward : MapsTo g segment segment)
    (smooth : Regular g) (slope : 0 < |deriv g c| ∧ |deriv g c| < 1)
    (inv : MapsTo P segment segment) (an : Regular P) (moved : P c ≠ c)
    (pts : Points g P x)

theorem value_eq (nz : deriv g c ≠ 0) {n : ℕ} {z d : ℝ} :
    value g P c n z = d ↔ |deriv (g^[n] ∘ P) z| = |deriv g c| ^ n * d := by
  rw [value,div_eq_iff (pow_ne_zero _ (abs_ne_zero.mpr nz)),mul_comm d]

include q hc forward smooth slope inv an moved pts in
theorem leading (no : ¬ Repeated g P c) :
    ∃ D : ℝ, 0 < D ∧ ∃ k : ℕ, 0 < k ∧
      Leading (fun n => series g P c x n - D) (deriv g c ^ k) := by
  have near := converge q hc forward slope inv moved pts
  have step := displacement q hc forward slope inv moved pts an
  let F := fun y => deriv (q.h ∘ P) y / deriv q.h y
  let M := fun y => |F y|
  have reg := (Swap.coordinate q).compose an inv
  have nz : F c ≠ 0 := div_ne_zero (reg.nz _ hc) (q.regular _ hc)
  have analytic : AnalyticAt ℝ M c :=
    analytic_abs ((reg.smooth.deriv _ hc).div (q.analytic.deriv _ hc) (q.regular _ hc)) nz
  have actual (n : ℕ) : series g P c x n = M (x n) := by
    have key := q.periodic_value forward smooth.smooth inv an.smooth
      (abs_pos.mp slope.1) (pts n).1 (pts n).2
      ((value_eq (abs_pos.mp slope.1)).mp (rfl : value g P c n (x n) = _))
    unfold M F series
    rw [abs_div,key,mul_div_cancel_left₀ _ (abs_ne_zero.mpr (q.regular _ (pts n).1))]
  have change : ¬ ∀ᶠ n in atTop, M (x n) = M c := by
    intro same
    refine no ⟨M c,same.frequently.mono fun n hn => ⟨x n,(pts n).1,(pts n).2,?_⟩⟩
    exact (value_eq (abs_pos.mp slope.1)).mp ((actual n).trans hn)
  obtain ⟨k,hk,top⟩ := order analytic near step change
  refine ⟨M c,abs_pos.mpr nz,k,hk,?_⟩
  simpa only [actual] using top

end CutOverlaps.Line.Period
