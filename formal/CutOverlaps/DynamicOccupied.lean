import CutOverlaps.DynamicVariance

/-! Bad histories are counted by Birkhoff for the fixed block shift.
A selector may change from block to block. It is compared against
the same history event in every policy. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}


def pastVisits (a : ℕ) (B : Set (Path A)) (m : ℕ) (x : Path A) :=
  ∑ i ∈ range m, B.indicator (fun _ => (1:ℝ)) (shift (↑(i*a)) x)

abbrev filtration (A : Type*) [MeasurableSpace A] (a i : ℕ) := history A (i*a)

omit [MeasurableSingletonClass A] [Fintype A] in
theorem occupied (ha : 0 < a) {B : Set (Path A)} (mB : MeasurableSet B)
    (small : p.law.real B ≤ 1/4) {b : ℝ} (pos : 0 < b) :
    ∀ᶠ m : ℕ in atTop, p.law.real {x | ↑m/2 < pastVisits a B m x} < b := by
  let f := B.indicator (fun _ => (1:ℝ))
  have mf : Measurable f := measurable_const.indicator mB
  have mass : (∫ x, f x ∂p.law) < 1/2 := by
    change (∫ x, B.indicator (1:Path A → ℝ) x ∂p.law) < 1/2
    rw [integral_indicator_one mB]
    linarith only [small]
  have nn (x) : 0 ≤ f x := by simp [f,Set.indicator]; split <;> norm_num
  have h := Drift.point_upper (p.ergodic (b := a) (by omega)) mf
    ((integrable_const _).indicator mB) nn mass
  have eq (m : ℕ) (x) : Drift.total (shift a) f m x = pastVisits a B m x := by
    simp only [Drift.total,shift_iterate,pastVisits,Nat.cast_mul,f]
  let S (m : ℕ) := {x | ↑m/2 < pastVisits a B m x}
  have me (m) : MeasurableSet (S m) := measurableSet_lt measurable_const
    (Finset.measurable_sum _ (fun i _ => mf.comp (measurable_shift _)))
  apply (rare_events p.law me ?_).eventually_lt_const pos
  filter_upwards [h] with x hx
  filter_upwards [hx] with m hm
  rw [eq] at hm
  exact not_lt.mpr (show pastVisits a B m x ≤ ↑m/2 by linarith only [hm])

theorem compared (W : ι → Word A a → Prop) (u : Policy A ι a)
    {B : Set (Path A)} (mB : MeasurableSet[history A 0] B)
    {ρ : ℝ} (pos : 0 < ρ)
    (lo : ∀ v, ∀ᵐ x ∂p.law, x ∉ B →
      8*ρ ≤ posterior (history A 0) p.law (prefixEvent (W v)) x) (m : ℕ) :
    ∀ᵐ x ∂p.law, 4*ρ*((m:ℝ) - pastVisits a B m x) ≤
      visits (events W u) m x + deviation p.law (filtration A a) (events W u) m x := by
  let E := events W u
  let G := filtration A a
  have low (i : ℕ) : ∀ᵐ x ∂p.law,
      4*ρ*(1 - B.indicator (fun _ => (1:ℝ)) (shift (↑(i*a)) x)) ≤ posterior (G i) p.law (E i) x := by
    filter_upwards [selected_floor p W (u i) mB lo pos,
      within p.law (sub _ (i*a)) (sub _ _ _ (measurable_hit W (u i)))] with x h hx
    by_cases inside : shift (↑(i*a)) x ∈ B
    · rw [Set.indicator_of_mem inside,sub_self,mul_zero]
      exact hx.1
    rw [Set.indicator_of_notMem inside,sub_zero,mul_one]
    exact h inside
  filter_upwards [ae_all_iff.mpr low] with x hx
  have h := sum_le_sum (s := range m) (fun i _ => hx i)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one] at h
  unfold visits deviation delta
  rw [sum_sub_distrib,add_sub_cancel]
  exact h

end CutOverlaps.Dictionary.Past.Dynamic
