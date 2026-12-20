import ChainOptima.Obstruction.FourSums

/-! Realization of the weights as genuine finite positive measures,
including a bound on the entire countable sum. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open SharpChain SharpChain.Sample MeasureTheory Node
open scoped ENNReal

variable {a b c d : ℝ} {μ : Measure Node}

def law (a b c d : ℝ) : Measure Node :=
  Measure.sum (fun x : Node => ENNReal.ofReal (w a b c d x) • Measure.dirac x)

def Models (μ : Measure Node) (a b c d : ℝ) : Prop :=
  ∀ x, atom μ x = w a b c d x

theorem Good.finite (h : Good a b c d) : IsFiniteMeasure (law a b c d) := by
  constructor
  rw [law,Measure.sum_apply _ MeasurableSet.univ,ENNReal.tsum_eq_iSup_sum' cover cover_all]
  apply lt_of_le_of_lt (b := ENNReal.ofReal (a+d+(2*(d+c)+4*b)+(a+d+c)/4)) _ ENNReal.ofReal_lt_top
  apply iSup_le
  intro n
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_univ _),mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => h x)]
  exact ENNReal.ofReal_le_ofReal (h.cover_cap n)

theorem Good.models (h : Good a b c d) : Models (law a b c d) a b c d := by
  intro x
  unfold atom
  rw [measureReal_def,law,Measure.sum_apply _ (measurableSet_singleton x),tsum_eq_single x]
  · rw [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (Set.mem_singleton x),
      mul_one,ENNReal.toReal_ofReal (h x)]
  intro y hy
  simp [Measure.smul_apply,hy]

theorem Models.legal (h : Models μ a b c d) : Good a b c d := by
  intro x
  rw [← h x]
  exact measureReal_nonneg

variable [IsFiniteMeasure μ]

theorem Models.real (h : Models μ a b c d) (T : Finset Node) :
    μ.real T = ∑ x ∈ T, w a b c d x := by
  rw [real_atoms]
  exact Finset.sum_congr rfl (fun x _ => h x)

theorem Models.universal (h : Models μ a b c d) :
    μ.real (branch 0) = a+d+c := by rw [h.real,Four.universal]

theorem Models.terminal (h : Models μ a b c d) (n : ℕ) :
    μ.real (branch (n+1)) = a+d+c - probe d b c n := by rw [h.real,Four.terminal]

theorem Models.prefix (h : Models μ a b c d) (n : ℕ) :
    μ.real (prefixSet n) ≤ a+d := by rw [h.real]; exact h.legal.prefix_cap n

theorem Models.finite_upper (h : Models μ a b c d) {T : Finset Node} (ht : LinearSet T) :
    μ.real T ≤ a+d+c := by
  by_cases hz : ∃ i, test i ∈ T
  · obtain ⟨i,hi⟩ := hz
    have hs : (T : Set Node) ⊆ {test i} := fun _ hx => test_only (ht hx hi)
    have hm : μ.real T ≤ atom μ (test i) := measureReal_mono hs
    rw [h (test i)] at hm
    exact (hm.trans (h.legal.test_small i)).trans (div_le_self h.legal.H0 (by norm_num))
  by_cases hl : ∃ i, leaf i ∈ T
  · obtain ⟨i,hi⟩ := hl
    have hs : T ⊆ branch i := fun _ hx => leaf_branch (ht hx hi)
    apply (measureReal_mono (μ := μ) (Finset.coe_subset.mpr hs)).trans
    cases i with
    | zero => exact h.universal.le
    | succ i => rw [h.terminal]; exact sub_le_self _ (h.legal.first i)
  have hs := prefix_bound T (fun i hi => hz ⟨i,hi⟩) (fun i hi => hl ⟨i,hi⟩)
  exact (measureReal_mono (Finset.coe_subset.mpr hs)).trans
    ((h.prefix _).trans (le_add_of_nonneg_right h.legal.c0))

theorem Models.winner (h : Models μ a b c d) : BestChain μ (branch 0) := by
  refine ⟨branch_linear _,le_antisymm ?_ (distance_le μ _ (branch_linear _))⟩
  apply le_csInf (outside_nonempty μ)
  rintro _ ⟨T,ht,rfl⟩
  rw [measureReal_compl (branch 0).measurableSet,measureReal_compl T.measurableSet,h.universal]
  exact sub_le_sub_left (h.finite_upper ht) _

theorem Models.value (h : Models μ a b c d) : chainDistance μ = μ.real Set.univ - (a+d+c) := by
  rw [← h.winner.2,measureReal_compl (branch 0).measurableSet,h.universal]

theorem Models.best_iff (h : Models μ a b c d) {T : Finset Node} :
    BestChain μ T ↔ LinearSet T ∧ μ.real T = a+d+c := by
  rw [BestChain,measureReal_compl T.measurableSet,h.value,sub_right_inj]

end ChainOptima.Obstruction.Four
