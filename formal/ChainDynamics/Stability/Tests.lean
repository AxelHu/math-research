import ChainDynamics.Stability.Oscillation

/-! Rank-Lipschitz observables. Distance is measured by the difference of
the ranks of join and meet. The sum after pairing with a fixed element
is again an admissible observable. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Dimension

open MeasureTheory

variable {X : Type*} [Lattice X] [MeasurableSpace X] (D : Dimension X)

structure RankTest (f : X → ℝ) : Prop where
  measurable : Measurable f
  bound : ∀ x y : X, x ≤ y → |f x - f y| ≤ D.rankR y - D.rankR x

def difference (x y : X) : ℝ := D.rankR (x ⊔ y) - D.rankR (x ⊓ y)

omit [MeasurableSpace X] in
theorem difference_nonneg (x y : X) : 0 ≤ D.difference x y :=
  sub_nonneg.mpr (D.rankR_mono (inf_le_left.trans le_sup_left))

theorem difference_measurable (op : Operations X) (hd : Measurable D.dim) (y : X) :
    Measurable (fun x => D.difference x y) :=
  ((D.rankR_measurable hd).comp (op.join.comp (measurable_id.prodMk measurable_const))).sub
    ((D.rankR_measurable hd).comp (op.meet.comp (measurable_id.prodMk measurable_const)))

theorem bit_rankTest {U : Set X} (hU : MeasurableSet U) : D.RankTest (bit U) := by
  refine ⟨measurable_const.indicator hU, ?_⟩
  intro x y hxy
  rcases hxy.eq_or_lt with h | h
  · subst y
    simp
  have hr : D.rankR x + 1 ≤ D.rankR y := by
    unfold rankR
    exact_mod_cast Nat.succ_le_of_lt (D.strict h)
  have hu : |bit U x - bit U y| ≤ 1 := by
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [bit, hx, hy]
  linarith

def pairTest (f : X → ℝ) (z : X × X) : ℝ := f (z.1 ⊓ z.2) + f (z.1 ⊔ z.2)

variable {D} {f : X → ℝ}

namespace RankTest

variable (hf : D.RankTest f)

include hf

theorem bound_all (x y : X) : |f x - f y| ≤ D.difference x y := by
  have h₁ := hf.bound (x ⊓ y) x inf_le_left
  have h₂ := hf.bound (x ⊓ y) y inf_le_right
  rw [abs_sub_comm] at h₁
  apply (abs_sub_le _ (f (x ⊓ y)) _).trans
  unfold Dimension.difference
  linarith only [h₁, h₂, D.rankR_modular x y]

theorem pair_right (op : Operations X) (z : X) :
    D.RankTest (fun x => pairTest f (x, z)) := by
  have hm : Measurable (fun x => x ⊓ z) :=
    op.meet.comp (measurable_id.prodMk measurable_const)
  have hj : Measurable (fun x => x ⊔ z) :=
    op.join.comp (measurable_id.prodMk measurable_const)
  refine ⟨(hf.measurable.comp hm).add (hf.measurable.comp hj), ?_⟩
  intro x y hxy
  have h₁ := hf.bound (x ⊓ z) (y ⊓ z) (inf_le_inf_right _ hxy)
  have h₂ := hf.bound (x ⊔ z) (y ⊔ z) (sup_le_sup_right hxy _)
  change |(f (x ⊓ z) + f (x ⊔ z)) - (f (y ⊓ z) + f (y ⊔ z))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1, (abs_le.mp h₁).2, (abs_le.mp h₂).1,
    (abs_le.mp h₂).2, D.rankR_modular x z, D.rankR_modular y z]

theorem pair_left (op : Operations X) (z : X) :
    D.RankTest (fun x => pairTest f (z, x)) := by
  have he : (fun x => pairTest f (z, x)) = (fun x => pairTest f (x, z)) := by
    funext x
    simp only [pairTest, inf_comm z x, sup_comm z x]
  rw [he]
  exact hf.pair_right op z

variable [OrderTop X]

theorem span (x y : X) : |f x - f y| ≤ D.rankR ⊤ := by
  refine (hf.bound_all x y).trans ?_
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (D.rankR_mono le_top)

theorem bounds : ∃ a : ℝ, (∀ x, a ≤ f x) ∧ (∀ x, f x ≤ a + D.rankR ⊤) := by
  have h₁ : BddBelow (Set.range f) := by
    refine ⟨f ⊤ - D.rankR ⊤, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [(abs_le.mp (hf.span ⊤ x)).2]
  refine ⟨sInf (Set.range f), fun x => csInf_le h₁ (Set.mem_range_self x), ?_⟩
  intro x
  apply sub_le_iff_le_add.mp
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  linarith [(abs_le.mp (hf.span x y)).2]

theorem test : Test f := by
  obtain ⟨a, ha, hb⟩ := hf.bounds
  exact fun μ _ => bounded_integrable hf.measurable ha hb μ

theorem pair_integrable (op : Operations X) (μ ν : ProbabilityMeasure X) :
    Integrable (pairTest f) ((μ : Measure X).prod (ν : Measure X)) := by
  obtain ⟨a, ha, hb⟩ := hf.bounds
  exact bounded_integrable ((hf.measurable.comp op.meet).add (hf.measurable.comp op.join))
    (fun _ => add_le_add (ha _) (ha _)) (fun _ => add_le_add (hb _) (hb _)) _

end RankTest

end AnalyticSpectrum.Uncross.Dimension
