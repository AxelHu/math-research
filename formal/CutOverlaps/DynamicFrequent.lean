import CutOverlaps.DynamicOccupied

/-! A uniform positive proportion of large rebates, without a
common family of winning words. The starting time may depend on
the fixed block length and the tests, never on the policy. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}


theorem many_visits {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (a : ℕ), 0 < a → ∀ (W : ι → Word A a → Prop),
      (∀ v, c ≤ p.law.real (prefixEvent (W v))) →
      ∀ b : ℝ, 0 < b →
      ∀ᶠ m : ℕ in atTop, ∀ u : Policy A ι a,
        p.law.real {x | visits (events W u) m x < ρ*m} ≤ b := by
  obtain ⟨ρ,pos,floor⟩ := common_floor (ι := ι) p hc
  refine ⟨ρ,pos,?_⟩
  intro n live W hi b hb
  obtain ⟨B,mB,small,lo⟩ := floor n W hi
  let G := filtration A n
  have bound (i) : G i ≤ (inferInstance : MeasurableSpace (Path A)) := sub _ _
  have incr : Monotone G := fun _ _ le => grows (Nat.mul_le_mul_right _ le)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/(ρ^2*(b/2)))
  filter_upwards [occupied p live (sub A 0 _ mB) small (half_pos hb),
    eventually_ge_atTop N,eventually_gt_atTop 0] with m marked le pm u
  let E := events W u
  have known (i) : MeasurableSet[G (i+1)] (E i) := by
    unfold G filtration
    rw [Nat.succ_mul]
    exact measurable_hit W (u i)
  have sz : 1 ≤ ρ^2*(b/2)*m := by
    rw [mul_comm _ (m:ℝ)]
    exact (div_le_iff₀ (by positivity)).mp (hN.le.trans (Nat.cast_le.mpr le))
  have tail := deviation_tail p.law G E bound incr known pos pm sz
  let X := {x | (m:ℝ)/2 < pastVisits n B m x}
  let Y := {x | ρ*m ≤ deviation p.law G E m x}
  have inc : {x | visits E m x < ρ*m} ≤ᵐ[p.law] (X ∪ Y : Set (Path A)) := by
    filter_upwards [compared p W u mB pos lo m] with x hx
    intro h
    change visits E m x < ρ*m at h
    change 4*ρ*((m:ℝ) - pastVisits n B m x) ≤
      visits E m x + deviation p.law G E m x at hx
    by_cases bad : (m:ℝ)/2 < pastVisits n B m x
    · exact Or.inl bad
    apply Or.inr
    change ρ*m ≤ deviation p.law G E m x
    linarith only [hx,h,mul_le_mul_of_nonneg_left (not_lt.mp bad) pos.le]
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae inc)).trans
    ((measureReal_union_le X Y).trans ((add_le_add marked.le tail).trans_eq (add_halves b)))

end CutOverlaps.Dictionary.Past.Dynamic
