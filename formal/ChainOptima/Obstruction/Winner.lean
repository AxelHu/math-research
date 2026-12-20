import ChainOptima.Obstruction.Separation

/-! Along a parabolic arc the unique optimum visits every branch.
The optimal mass agrees with a fixed cubic at the sample parameters. -/

noncomputable section
namespace ChainOptima.Obstruction

open SharpChain SharpChain.Sample MeasureTheory Node

def u (n : ℕ) := 2 * r n
def peak (t : ℝ) := 1 + t + t^3 / 4

theorem u_pos (n : ℕ) : 0 < u n := mul_pos (by norm_num) (r_pos n)

theorem u_anti : StrictAnti u := fun _ _ h => mul_lt_mul_of_pos_left (r_anti h) (by norm_num)

theorem u_one (n : ℕ) : u n ≤ 1 := by unfold u; linarith only [r_half n]

theorem peak_strict (n : ℕ) : 1 + u n < peak (u n) :=
  lt_add_of_pos_right _ (div_pos (pow_pos (u_pos _) 3) (by norm_num))

theorem score_curve (n i : ℕ) :
    score 1 (u n) (u n ^ 2) i = peak (u n) - u n * (r i - r n)^2 := by
  unfold score peak u
  ring

theorem score_self (n : ℕ) : score 1 (u n) (u n ^ 2) n = peak (u n) := by
  simp [score_curve]

theorem score_upper (n i : ℕ) : score 1 (u n) (u n ^ 2) i ≤ peak (u n) := by
  rw [score_curve]
  exact sub_le_self _ (mul_nonneg (u_pos _).le (sq_nonneg _))

theorem score_rigid {n i : ℕ} (h : peak (u n) ≤ score 1 (u n) (u n ^ 2) i) : i = n := by
  by_contra hi
  have hh := mul_pos (u_pos n) (sq_pos_of_ne_zero (sub_ne_zero.mpr (r_anti.injective.ne hi)))
  rw [score_curve] at h
  exact (not_lt.mpr h) (sub_lt_self _ hh)

theorem branch_pos (n : ℕ) {x : Node} (hx : x ∈ branch n) :
    0 < weight 1 (u n) (u n ^ 2) x := by
  cases x with
  | root => exact one_pos
  | spine i => exact mul_pos (u_pos _) (r_pos i)
  | leaf i =>
    have hi : r i ^ 2 < r i := by
      rw [pow_two]
      exact mul_lt_of_lt_one_right (r_pos i) (r_lt i)
    exact add_pos (mul_pos (u_pos _) (sub_pos.mpr hi))
      (mul_pos (pow_pos (u_pos _) _) (r_pos i))
  | test i => simp [branch,prefixSet] at hx

variable {μ : Measure Node} [IsFiniteMeasure μ] {n : ℕ} {T : Finset Node}

theorem Realizes.unique (h : Realizes μ 1 (u n) (u n ^ 2)) (ht : BestChain μ T) :
    T = branch n := by
  have he : peak (u n) ≤ μ.real T := by
    have hh := ht.compare (branch n) (branch_linear n)
    rw [measureReal_compl T.measurableSet,measureReal_compl (branch n).measurableSet,
      h.on_branch,score_self] at hh
    linarith only [hh]
  by_cases hz : ∃ i, test i ∈ T
  · obtain ⟨i,hi⟩ := hz
    have hs : (T : Set Node) ⊆ {test i} := fun _ hx => test_only (ht.1 hx hi)
    have hm : peak (u n) ≤ atom μ (test i) := he.trans (measureReal_mono hs)
    rw [h (test i)] at hm
    exact (not_lt.mpr hm ((h.legal.test_below (pow_pos (u_pos n) 2) i).trans_le
      (score_upper _ 0))).elim
  by_cases hl : ∃ i, leaf i ∈ T
  · obtain ⟨i,hi⟩ := hl
    have hs : T ⊆ branch i := fun _ hx => leaf_branch (ht.1 hx hi)
    have hm := he.trans (measureReal_mono (Finset.coe_subset.mpr hs))
    rw [h.on_branch] at hm
    obtain rfl := score_rigid hm
    apply Finset.Subset.antisymm hs
    intro x hx
    by_contra hn
    have hi : insert x T ⊆ branch i := Finset.insert_subset hx hs
    have hu := measureReal_mono (μ := μ) (Finset.coe_subset.mpr hi)
    rw [h.on_branch,score_self,real_atoms,Finset.sum_insert hn,h x,← real_atoms μ T] at hu
    exact (not_lt.mpr hu) (he.trans_lt (lt_add_of_pos_left _ (branch_pos i hx)))
  have hs := prefix_bound T (fun i hi => hz ⟨i,hi⟩) (fun i hi => hl ⟨i,hi⟩)
  exact (not_lt.mpr ((he.trans (measureReal_mono (Finset.coe_subset.mpr hs))).trans
    (h.prefix_upper _)) (peak_strict n)).elim

theorem Realizes.winner (h : Realizes μ 1 (u n) (u n ^ 2)) : BestChain μ (branch n) := by
  obtain ⟨_,he⟩ := h.gap
  obtain ⟨T,ht⟩ := he.attained
  exact h.unique ht ▸ ht

theorem Realizes.value (h : Realizes μ 1 (u n) (u n ^ 2)) :
    chainDistance μ = μ.real Set.univ - peak (u n) := by
  rw [← h.winner.2,measureReal_compl (branch n).measurableSet,h.on_branch,score_self]

end ChainOptima.Obstruction
