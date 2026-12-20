import LinearRate.TwoInitial

/-! At time zero the universal crossing and finite-window bounds
are one. They are attained exactly by a full internal law without
point masses. An infinite internal set always suffices for sharpness
as a supremum, regardless of whether there is a diffuse law. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory

variable {X : Type*} [Lattice X] [OrderTop X] [MeasurableSpace X]
  (μ : ProbabilityMeasure X) (D : Dimension X) (op : Operations X)

def fullDust : Prop := internal D μ = 1 ∧ ∀ x ∈ interiorSet D, point μ x = 0

theorem point_iterate_zero (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x : X} (hx : x ∈ interiorSet D) (k : ℕ) :
    point (op.iterate μ k) x = 0 ↔ point μ x = 0 := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [op.iterate_succ,point_step_zero _ D op hd h hx]
    exact ih

include op in
theorem full_dust_crossing (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hf : fullDust μ D) : prob μ = 1 := by
  have hm := interior_measurable D hd
  have ho (x : X) (hx : x ∉ interiorSet D) : bit (interiorSet D) x = 0 :=
    Set.indicator_of_notMem hx _
  have he := density μ D op hd h (bit (interiorSet D)) (measurable_const.indicator hm)
    (bit_nonneg _) (bit_le _) ho
  have hz (x : X) : bit (interiorSet D) x * keep μ x = 0 := by
    by_cases hx : x ∈ interiorSet D
    · rw [keep,degree_eq D op μ hd h hx,hf.2 x hx,hf.1,sub_zero,sub_self,mul_zero]
    rw [ho x hx,zero_mul]
  rw [bit_mass hm] at he
  simp_rw [hz] at he
  rw [integral_zero] at he
  change internal D (op.uncross μ) = 0 at he
  rw [internal_step μ D op hd h,hf.1] at he
  exact (sub_eq_zero.mp he).symm

theorem initial_interval (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (k : ℕ) :
    tv μ (op.iterate μ k) = internal D μ - internal D (op.iterate μ k) := by
  have ht := tv_between μ D op hd h 0 k
  rw [op.iterate_zero,zero_add] at ht
  have he := internal_between op μ D hd h 0 k
  rw [op.iterate_zero,add_zero] at he
  exact ht.trans he.symm

theorem initial_interval_bounds (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {k : ℕ} (hk : 1 ≤ k) :
    prob μ ≤ tv μ (op.iterate μ k) ∧ tv μ (op.iterate μ k) ≤ 1 := by
  rw [initial_interval μ D op hd h]
  refine ⟨?_, (sub_le_self _ (internal_nonneg D _)).trans (internal_le D μ)⟩
  induction k, hk using Nat.le_induction with
  | base =>
    change prob μ ≤ internal D μ - internal D (op.uncross μ)
    rw [internal_step μ D op hd h]
    linarith only
  | succ k _ ih =>
    rw [op.iterate_succ,internal_step _ D op hd h]
    exact ih.trans (sub_le_sub_left (sub_le_self _ (prob_nonneg _)) _)

theorem initial_unit (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {k : ℕ} (hk : 1 ≤ k) :
    (prob μ = 1 ↔ fullDust μ D) ∧ (tv μ (op.iterate μ k) = 1 ↔ fullDust μ D) := by
  obtain ⟨hl,hu⟩ := initial_interval_bounds μ D op hd h hk
  have he : tv μ (op.iterate μ k) = 1 → fullDust μ D := by
    intro ht
    rw [initial_interval μ D op hd h] at ht
    refine ⟨by linarith only [ht,internal_le D μ,internal_nonneg D (op.iterate μ k)],?_⟩
    intro x hx
    apply (point_iterate_zero μ D op hd h hx k).mp
    exact le_antisymm ((point_le _ D hx).trans (by linarith only [ht,internal_le D μ]))
      (point_nonneg _ _)
  have hf := full_dust_crossing μ D op hd h
  exact ⟨⟨fun hz => he (le_antisymm hu (hz.ge.trans hl)),hf⟩,
    ⟨he,fun hh => le_antisymm hu ((hf hh).ge.trans hl)⟩⟩

theorem infinite_approximation (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hi : (interiorSet D).Infinite) {r : ℝ} (hr : r < 1) :
    ∃ ν : ProbabilityMeasure X, r < prob ν ∧ ∀ k : ℕ, 1 ≤ k → r < tv ν (op.iterate ν k) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 (1 / (1-r)))
  obtain ⟨S,hs,he⟩ := Set.Infinite.exists_subset_card_eq hi m
  obtain ⟨hm1,hm2⟩ := max_lt_iff.mp hm
  have hn : 2 ≤ S.card := by
    rw [he]
    exact_mod_cast (show 1 < (m:ℝ) from hm1)
  obtain ⟨ν,hν,hu⟩ := flat_exists D op hd hs (by omega)
  have hp : r < prob ν := by
    rw [(initial_crossing ν D op hd h hν hn).2.mpr hu,flatRatio,he]
    have hz := (div_lt_iff₀ (sub_pos.mpr hr)).mp hm2
    have hx : 0 < (m:ℝ) := zero_lt_one.trans hm1
    have hh : 1 / (m:ℝ) < 1-r := (div_lt_iff₀ hx).mpr (by linarith only [hz])
    linarith only [hh]
  exact ⟨ν,hp,fun _ hk => hp.trans_le (initial_interval_bounds ν D op hd h hk).1⟩

end LinearRate.RankTwo
