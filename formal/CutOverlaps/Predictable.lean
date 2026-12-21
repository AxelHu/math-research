import CutOverlaps.Split

/-! If the conditional probability of a word given an arbitrary
finite exterior report exceeds D times its marginal, these
favoured words have total probability at most 1/D after the two
cuts. Reverse absolute continuity transfers one bound back to the
true law, uniformly over lengths and reports. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps

variable {A : Type*} [MeasurableSpace A] (p : Process A)

def favoured (D : ℝ) (S : Set (Path A)) {n : ℕ} (w : Word A n) :=
  (D * wordProb p w) * p.law.real S < p.law.real (wordEvent w ∩ S)

def overpredicted (n : ℕ) (F : Cells (Path A)) (D : ℝ) :=
  ⋃ S ∈ F.parts, S ∩ prefixEvent (b := n) (favoured p D S)

variable [MeasurableSingletonClass A] [Fintype A] {n : ℕ}
    {F : Cells (Path A)} {D : ℝ} {S : Set (Path A)}

theorem overpredicted_measurable (n : ℕ) (F : Cells (Path A)) (D : ℝ) :
    MeasurableSet (overpredicted p n F D) :=
  F.parts.measurableSet_biUnion fun _ h => (F.part_meas h).inter (prefix_measurable _)

theorem favoured_words (hS : MeasurableSet S) :
    D * (∑ w ∈ (Finset.univ : Finset (Word A n)).filter (favoured p D S),
      wordProb p w) ≤ 1 := by
  let f := fun w : Word A n => favoured p D S w
  by_cases hz : p.law.real S = 0
  · have empty : Finset.univ.filter f = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro w hw
      have e : favoured p D S w := (Finset.mem_filter.mp hw).2
      rw [favoured,hz,mul_zero] at e
      exact e.not_ge ((measureReal_mono inter_subset_right).trans_eq hz)
    change D * (∑ w ∈ Finset.univ.filter f, wordProb p w) ≤ 1
    rw [empty,Finset.sum_empty,mul_zero]
    exact zero_le_one
  have pos := lt_of_le_of_ne (show 0 ≤ p.law.real S from measureReal_nonneg) (Ne.symm hz)
  apply le_of_mul_le_mul_right _ pos
  rw [one_mul,Finset.mul_sum,Finset.sum_mul]
  calc
    _ ≤ ∑ w ∈ Finset.univ.filter f, p.law.real (wordEvent w ∩ S) :=
      Finset.sum_le_sum fun w hw => le_of_lt (show favoured p D S w from (Finset.mem_filter.mp hw).2)
    _ = p.law.real (prefixEvent f ∩ S) := p.prefix_sum f hS
    _ ≤ _ := measureReal_mono inter_subset_right

theorem split_row (hD : 0 ≤ D) (hF : Cells.exterior n F) (hS : S ∈ F.parts) :
    D * (split p n).real (S ∩ prefixEvent (b := n) (favoured p D S)) ≤
      (joint p.law n).real S := by
  let f := fun w : Word A n => favoured p D S w
  let t := Finset.univ.filter f
  have sub : S ∩ prefixEvent f ⊆ ⋃ w ∈ t, S ∩ wordEvent w := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨block 0 n x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hx.2⟩,hx.1,rfl⟩
  have b := (measureReal_mono (μ := split p n) sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le t (fun w => S ∩ wordEvent w))
  refine (mul_le_mul_of_nonneg_left b hD).trans ?_
  simp only [split_independent p hF hS,←Finset.mul_sum]
  rw [mul_left_comm]
  exact mul_le_of_le_one_right measureReal_nonneg
    (favoured_words p (n := n) (F.part_meas hS))

theorem split_overpredicted (hD : 0 ≤ D) (hF : Cells.exterior n F) :
    D * (split p n).real (overpredicted p n F D) ≤ 1 := by
  have a := measureReal_biUnion_finset_le (μ := split p n) F.parts
    (fun S => S ∩ prefixEvent (b := n) (favoured p D S))
  refine (mul_le_mul_of_nonneg_left a hD).trans ?_
  rw [Finset.mul_sum]
  have b := F.mass_sum (joint p.law n) MeasurableSet.univ
  simp only [univ_inter,probReal_univ] at b
  exact (Finset.sum_le_sum fun _ h => split_row p hD hF h).trans_eq b

theorem uniform_exterior {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ n F, Cells.exterior n F →
      p.law.real (overpredicted p n F D) ≤ η := by
  obtain ⟨δ,hδ,e⟩ := (from_split p).small hη
  let D := max 1 (1/δ)
  have b : 1 ≤ D := le_max_left _ _
  have d := zero_lt_one.trans_le b
  refine ⟨D,b,fun n F hF => (e n _ (overpredicted_measurable p n F D) ?_).le⟩
  apply le_of_mul_le_mul_left _ d
  exact (split_overpredicted p d.le hF).trans ((div_le_iff₀ hδ).mp (le_max_right _ _))

end CutOverlaps
