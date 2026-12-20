import RankTwoDynamics.TopPair

/-! All internal atoms attaining the largest positive mass. Their
multiplicity is finite and the remaining point masses satisfy a
strict relative gap which is preserved by the evolution. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

structure Leaders (S : Finset X) (a η : ℝ) : Prop where
  populated : S.Nonempty
  internal : (S : Set X) ⊆ interiorSet D
  pos : 0 < a
  gap : 0 < η
  gap_le : η ≤ 1
  mass : ∀ x ∈ S, point μ x = a
  rest : ∀ x ∈ interiorSet D, x ∉ S → point μ x ≤ (1-η)*a

include op in
theorem leaders_exist (hd : Measurable D.dim)
    (hp : ∃ x ∈ interiorSet D, 0 < point μ x) :
    ∃ S : Finset X, ∃ a η : ℝ, Leaders μ D S a η := by
  classical
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  obtain ⟨z, hz, hpos⟩ := hp
  obtain ⟨x, hx, hmax⟩ := maximum_point μ (show (interiorSet D).Nonempty from ⟨z, hz⟩)
  let a := point μ x
  have ha : 0 < a := hpos.trans_le (hmax z hz)
  let A := {y | y ∈ interiorSet D ∧ point μ y = a}
  have hf : A.Finite := (finite_heavy μ ha).subset fun _ hy => hy.2.ge
  let S := hf.toFinset
  have hs (y : X) : y ∈ S ↔ y ∈ interiorSet D ∧ point μ y = a := hf.mem_toFinset
  have hS : S.Nonempty := ⟨x, (hs x).mpr ⟨hx, rfl⟩⟩
  have hi : (S : Set X) ⊆ interiorSet D := fun y hy => ((hs y).mp hy).1
  have hm (y : X) (hy : y ∈ S) := ((hs y).mp hy).2
  by_cases hne : (interiorSet D \ (S : Set X)).Nonempty
  · obtain ⟨t, ht, hu⟩ := maximum_point μ hne
    have ht' : point μ t < a := lt_of_le_of_ne (hmax t ht.1)
      (fun he => ht.2 ((hs t).mpr ⟨ht.1, he⟩))
    refine ⟨S, a, 1 - point μ t/a, hS, hi, ha, sub_pos.mpr ((div_lt_one ha).mpr ht'),
      sub_le_self _ (div_nonneg (point_nonneg μ t) ha.le), hm, ?_⟩
    intro y hy hn
    rw [sub_sub_cancel, div_mul_cancel₀ _ ha.ne']
    exact hu y ⟨hy, hn⟩
  exact ⟨S, a, 1, hS, hi, ha, zero_lt_one, le_refl _, hm,
    fun y hy hn => (hne ⟨y, hy, hn⟩).elim⟩

variable {S : Finset X} {a η : ℝ}

theorem leader_max (hl : Leaders μ D S a η) {x : X} (hx : x ∈ interiorSet D) :
    point μ x ≤ a := by
  by_cases hm : x ∈ S
  · exact (hl.mass x hm).le
  exact (hl.rest x hx hm).trans (mul_le_of_le_one_left hl.pos.le (sub_le_self _ hl.gap.le))

include op in
theorem leader_mass (hd : Measurable D.dim) (hl : Leaders μ D S a η) :
    (μ : Measure X).real (S : Set X) = (S.card : ℝ)*a := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  rw [← sum_measureReal_singleton]
  change (∑ x ∈ S, point μ x) = _
  rw [sum_congr rfl (fun x hx => hl.mass x hx), sum_const, nsmul_eq_mul]

include op in
theorem leader_capacity (hd : Measurable D.dim) (hl : Leaders μ D S a η) :
    (S.card : ℝ)*a ≤ internal D μ :=
  (leader_mass μ D op hd hl).symm.le.trans (measureReal_mono hl.internal)

theorem leader_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (hl : Leaders μ D S a η) :
    Leaders (op.uncross μ) D S (a*(1 - internal D μ + a)) η := by
  have hu : 0 ≤ 1 - internal D μ := sub_nonneg.mpr (internal_le D μ)
  have hv : 0 < 1 - internal D μ + a := add_pos_of_nonneg_of_pos hu hl.pos
  refine ⟨hl.populated, hl.internal, mul_pos hl.pos hv, hl.gap, hl.gap_le, ?_, ?_⟩
  · intro x hx
    rw [point_step μ D op hd h (hl.internal hx), hl.mass x hx]
  intro x hx hne
  rw [point_step μ D op hd h hx, ← mul_assoc]
  exact mul_le_mul (hl.rest x hx hne) (add_le_add_right (leader_max μ D hl hx) _)
    (add_nonneg hu (point_nonneg μ x)) ((point_nonneg μ x).trans (hl.rest x hx hne))

end LinearRate.RankTwo
