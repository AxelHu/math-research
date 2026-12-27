import Retention
import OneStatePair.LengthCriterion

/-!
# The endpoint fails, even for the lag-one ternary projection

Mix a single letter with one long word of the same word weight. In the
long row erase a quarter and one extra cylinder. This costs at most a
quarter of all the letters, but no row of length at least two retains
three quarters. The family being forced is a strict extension.
-/

noncomputable section
open MeasureTheory hiding cylinder
open Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample
open CutOverlaps.Dictionary.MetricCode.Orient.Dyadic (Digit coin)
open CutOverlaps.Dictionary.MetricCode.Orient.Competition.Delayed
open Scheme Rows

variable {s : ℕ}

/-- The long row has length n+1. The short row has length one. -/
def pair (n : ℕ) : Sample Bool where
  indices := Finset.univ
  weight _ := 1
  size j := if j then n+1 else 1
  nonneg _ _ := zero_le_one

theorem total (n : ℕ) : (pair n).total = (n:ℝ) + 2 := by
  change (∑ j : Bool, (1:ℝ) * (↑(if j then n+1 else 1 : ℕ) : ℝ)) = _
  simp only [Fintype.sum_bool]
  norm_num
  ring

theorem admissible (hs : s ∈ law.active) (n : ℕ) : (pair n).Valid law s s := by
  apply valid hs
  refine ⟨by rw [total]; positivity,?_⟩
  intro j _ _
  cases j <;> simp [pair]

theorem diverges (hs : s ∈ law.active) : Long pair law s s atTop := by
  apply (long_iff (Eventually.of_forall (admissible hs))).mpr
  apply tendsto_atTop.mpr
  intro r
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*r))] with n large
  change 2*r ≤ (n:ℝ) at large
  have e : (pair n).words = 2 := by norm_num [Sample.words,pair,Fintype.sum_bool]
  rw [Sample.averageLength,total,e]
  linarith only [large]

def extra (n : ℕ) : Set (Path Digit) :=
  cylinder 0 (fun _ : Fin 1 => (0 : Digit)) ∪
  cylinder 0 (fun _ : Fin (n+1) => (1 : Digit))

theorem measurable_extra (n : ℕ) : MeasurableSet (extra n) :=
  (cylinder_measurable _ _).union (cylinder_measurable _ _)

theorem extra_mass (n : ℕ) : law.μ.real (extra n) = 1/4 + (1/4:ℝ)^(n+1) := by
  have separate : Disjoint (cylinder 0 (fun _ : Fin 1 => (0 : Digit)))
      (cylinder 0 (fun _ : Fin (n+1) => (1 : Digit))) := by
    refine Set.disjoint_left.mpr ?_
    intro x h k
    have zero : x 0 = (0 : Digit) := by
      simpa only [block,Fin.val_zero,Nat.cast_zero,add_zero] using
        congrFun (show block 0 1 x = _ from h) (0 : Fin 1)
    have one : x 0 = (1 : Digit) := by
      simpa only [block,Fin.val_zero,Nat.cast_zero,add_zero] using
        congrFun (show block 0 (n+1) x = _ from k) (0 : Fin (n+1))
    exact (by decide : (0 : Fin 2) ≠ 1) (congrFun (zero.symm.trans one) 0)
  have uniform {m : ℕ} (w : Word Digit m) :
      law.μ.real (cylinder 0 w) = (1/4:ℝ)^m :=
    (Line.Iid.probability coin w).trans (word_mass w)
  rw [extra,measureReal_union separate (cylinder_measurable _ _),uniform,uniform,pow_one]

theorem extra_in_row (hs : s ∈ law.active) (n : ℕ) :
    law.μ.real (edge law s s (n+1) ∩ extra n) = 1/4 + (1/4:ℝ)^(n+1) := by
  have full : law.μ.real (edge law s s (n+1)) = 1 := mass_eq hs _
  have total : law.μ.real (edge law s s (n+1) ∪ extra n) = 1 :=
    le_antisymm measureReal_le_one (full.symm.trans_le
      (measureReal_mono Set.subset_union_left))
  have add := measureReal_union_add_inter (μ := law.μ) (s := edge law s s (n+1))
    (measurable_extra n)
  rw [full,total,extra_mass] at add
  exact add_left_cancel add

def deletion (n : ℕ) (j : Bool) : Set (Path Digit) := if j then extra n else ∅

theorem measurable_deletion (n : ℕ) (j : Bool) : MeasurableSet (deletion n j) := by
  cases j
  · exact MeasurableSet.empty
  exact measurable_extra n

private theorem overhead (n : ℕ) : ((n:ℝ)+1) * (1/4:ℝ)^(n+1) ≤ 1/4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.cast_succ,pow_succ _ (n+1)]
    calc
      _ ≤ ((n:ℝ)+1) * (1/4:ℝ)^(n+1) := by
        rw [← mul_assoc,mul_right_comm]
        exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by positivity)
      _ ≤ _ := ih

theorem affordable (hs : s ∈ law.active) (n : ℕ) :
    (pair n).deleted (fun j => fraction law s s ((pair n).size j) (deletion n j)) ≤ 1/4 := by
  have a : fraction law s s ((pair n).size true) (deletion n true) =
      1/4 + (1/4:ℝ)^(n+1) := by
    change fraction law s s (n+1) (extra n) = _
    rw [fraction,extra_in_row hs,mass_eq hs,div_one]
  have b : fraction law s s ((pair n).size false) (deletion n false) = 0 := by
    change fraction law s s 1 ∅ = 0
    simp [fraction]
  rw [Sample.deleted,total,div_le_iff₀ (by positivity)]
  simp only [show (pair n).indices = Finset.univ from rfl,Fintype.sum_bool,a,b,
    mul_zero,add_zero]
  change 1 * (↑(n+1) : ℝ) * _ ≤ _
  rw [Nat.cast_succ]
  linarith only [overhead n]

/-- Even a weak inequality at the limiting survival fraction fails. -/
theorem below_endpoint (hs : s ∈ law.active) (n : ℕ) (j : Bool)
    (big : 2 ≤ (pair n).size j) :
    law.μ.real (edge law s s ((pair n).size j) \ deletion n j) <
      3/4 * mass law s s ((pair n).size j) := by
  cases j
  · change 2 ≤ 1 at big
    omega
  change law.μ.real (edge law s s (n+1) \ extra n) < 3/4 * mass law s s (n+1)
  have split : law.μ.real (edge law s s (n+1) ∩ extra n) +
      law.μ.real (edge law s s (n+1) \ extra n) = mass law s s (n+1) :=
    measureReal_inter_add_diff (measurable_extra n)
  rw [extra_in_row hs,mass_eq hs] at split
  rw [mass_eq hs]
  linarith only [split,show (0:ℝ) < (1/4:ℝ)^(n+1) by positivity]


private theorem full_rate (hs : s ∈ law.active) :
    (system.scheme (entire law system)).rate = 0 := by
  haveI := Rows.often hs hs
  have lim := Rows.entropy (system.scheme (entire law system)) hs hs
  apply tendsto_nhds_unique lim
  exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
    (Eventually.of_forall fun m => by simp only [Rows.read,row_entire,zero_div])

private theorem two_bits : symbol Digit = 2 := by
  have card : Fintype.card Digit = 4 := by
    simp [Digit,CutOverlaps.Dictionary.MetricCode.Orient.Dyadic.Bit]
  rw [symbol,card,show (↑(4:ℕ) : ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num [mul_div_cancel_right₀ _ log_two_pos.ne']

theorem proper (hs : s ∈ law.active) : base < entire law system := by
  apply lt_of_le_of_ne (le_entire base)
  intro h
  have eq := exact_rate hs
  rw [h,full_rate hs] at eq
  norm_num at eq

theorem eligible (hs : s ∈ law.active) :
    value s base (entire law system) + (1/4) * Real.log (Fintype.card Digit) /
      Trip.chi law system.ρ < system.relative base + 1 := by
  have height_le : (height s (entire law system) : ℝ) ≤ height s base + 1 := by
    exact_mod_cast line_bound base s
  have dim : system.relative base = (3/2:ℝ) * factor law system := by
    rw [true_value hs,factor_exponent,div_eq_mul_inv]
  rw [value_eq,full_rate hs,zero_mul,add_zero,mul_div_assoc,← symbol_factor,two_bits,dim]
  linarith only [height_le,factor_pos law system]

/-- A concrete system with all the assumptions of the survival theorem.
No single observation of length at least two reaches the closed endpoint. -/
theorem endpoint_fails :
    ∃ s ∈ law.active,
      IsLeast (system.scores base s) (system.relative base) ∧
      base < entire law system ∧
      value s base (entire law system) + (1/4) * Real.log (Fintype.card Digit) /
        Trip.chi law system.ρ < system.relative base + 1 ∧
      Long pair law s s atTop ∧
      ∀ n, (∀ j, MeasurableSet (deletion n j)) ∧
        (pair n).deleted (fun j => fraction law s s ((pair n).size j) (deletion n j)) ≤ 1/4 ∧
        ∀ j, 2 ≤ (pair n).size j →
          law.μ.real (edge law s s ((pair n).size j) \ deletion n j) <
            3/4 * mass law s s ((pair n).size j) := by
  obtain ⟨s,hs⟩ := active
  exact ⟨s,hs,((input.compatible law).relative base s hs).1,proper hs,eligible hs,
    diverges hs,fun n => ⟨measurable_deletion n,affordable hs n,below_endpoint hs n⟩⟩

end CutOverlaps.History.Junction.Witness.Windows.Lengths.DelayExample
end
