import CutOverlaps.DynamicMass

/-! The forward cut yields a positive posterior on a common large
set of histories.  The threshold precedes both the word length and
the family of tests. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical Function
namespace CutOverlaps.Dictionary.Past.Dynamic
open Finset
variable {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    (p : Process A) {a j : ℕ}


theorem common_floor {c : ℝ} (hc : 0 < c) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (a : ℕ) (W : ι → Word A a → Prop),
      (∀ v, c ≤ p.law.real (prefixEvent (W v))) →
      ∃ B : Set (Path A), MeasurableSet[history A 0] B ∧ p.law.real B ≤ 1/4 ∧
        ∀ v, ∀ᵐ x ∂p.law, x ∉ B →
          8*ρ ≤ posterior (history A 0) p.law (prefixEvent (W v)) x := by
  have ac : Uniformly (fun _ : Unit => p.law) (fun _ => joint p.law 0) := by
    intro ε h
    obtain ⟨D,d,g⟩ := truncate p.cut h
    exact ⟨D,d,fun _ => g⟩
  obtain ⟨t,ht,cut⟩ := ac.small (show 0 < c*(1/4) by positivity)
  refine ⟨t/8,by positivity,?_⟩
  intro n W hi
  let E (v) := {x | posterior (history A 0) p.law (prefixEvent (W v)) x < t}
  have me (v) : MeasurableSet[history A 0] (E v) :=
    measurableSet_lt (posterior_known _ _ _) measurable_const
  suffices ∃ B : Set (Path A), MeasurableSet[history A 0] B ∧ p.law.real B ≤ 1/4 ∧
      ∀ v, E v ≤ᵐ[p.law] B by
    obtain ⟨B,mB,b,e⟩ := this
    refine ⟨B,mB,b,fun v => ?_⟩
    filter_upwards [e v] with x hx
    rw [show 8*(t/8) = t by ring]
    exact fun out => not_lt.mp (fun h => out (hx h))
  apply select_exception p.law (sub A 0) me (by norm_num)
  intro u S ms dis low J
  let Y (i) := S i ∩ prefixEvent (W (u i))
  have sm (i) := sub A 0 _ (ms i)
  have my (i) : MeasurableSet (Y i) := (sm i).inter (prefix_measurable _)
  have dy : Set.PairwiseDisjoint (↑J : Set ℕ) Y :=
    fun i _ j _ ne => (dis ne).mono Set.inter_subset_left Set.inter_subset_left
  have ds : Set.PairwiseDisjoint (↑J : Set ℕ) S := fun _ _ _ _ ne => dis ne
  have bill : p.law.real (⋃ i ∈ J, Y i) ≤ t := by
    rw [measureReal_biUnion_finset dy (fun i _ => my i)]
    refine (sum_le_sum fun i _ =>
      post_upper p.law (sub A 0) (ms i) (prefix_measurable (W (u i)))
        (d := t) (fun _ h => le_of_lt (low i h))).trans ?_
    rw [←mul_sum,←measureReal_biUnion_finset ds (fun i _ => sm i)]
    exact mul_le_of_le_one_right ht.le
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have h := cut () _ (J.measurableSet_biUnion (fun i _ => my i)) bill
  rw [measureReal_biUnion_finset dy (fun i _ => my i)] at h
  apply le_of_mul_le_mul_left _ hc
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) h.le
  intro i _
  unfold Y
  rw [independent p (ms i),mul_comm c]
  exact mul_le_mul_of_nonneg_left (hi _) measureReal_nonneg

end CutOverlaps.Dictionary.Past.Dynamic
