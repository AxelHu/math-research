import ResonantClocks.CylinderScale

/-! Local exponential bounds on sublevel probabilities are stable under
finite covers in the joint space of parameters and points. -/
noncomputable section
namespace ResonantClocks.Sublevel
open MeasureTheory Filter Topology Real Metric

variable {X P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]

open ResonantClocks.CodedEscape

theorem add_decay {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
      exp (-(a*t)) + exp (-(b*t)) ≤ exp (-(c*t)) := by
  let c := min a b / 2
  have hc : 0 < c := half_pos (lt_min ha hb)
  refine ⟨c,hc,?_⟩
  filter_upwards [price_of_constant 1 hc,eventually_ge_atTop 0] with t ht ht'
  rw [one_mul] at ht
  have H (d : ℝ) (hd : min a b ≤ d) : exp (-(d*t)) ≤ exp (-(c*t))/2 := by
    apply le_trans (b := exp (-(c*t) + -(c*t)))
    · rw [exp_le_exp,← neg_add,← add_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (by unfold c; linarith) ht')
    · rw [exp_add,div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left ht (exp_pos _).le
  exact (add_le_add (H a (min_le_left _ _)) (H b (min_le_right _ _))).trans_eq (add_halves _)

variable [MeasurableSpace X] {μ : Measure X} {f : X → P →L[ℝ] ℝ}

def Controls (μ : Measure X) (f : X → P →L[ℝ] ℝ) (U : Set (P × X)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ p : P, ‖p‖ ≤ 1 →
    μ.real {x | (p,x) ∈ U ∧ ‖f x p‖ ≤ exp (-t)} ≤ exp (-(c*t))

theorem empty_bound : Controls μ f ∅ := by
  refine ⟨1,one_pos,Eventually.of_forall ?_⟩
  intro t p _
  simp [measureReal_def,(exp_pos _).le]

theorem value_bound [TopologicalSpace X] {p : P} {x : X} (hc : ContinuousAt f x) (hne : f x p ≠ 0) :
    ∃ U ∈ 𝓝 (p,x), Controls μ f U := by
  let a := ‖f x p‖ / 2
  have ha : 0 < a := half_pos (norm_pos_iff.mpr hne)
  have he : ContinuousAt (fun z : P × X => ‖f z.2 z.1‖) (p,x) :=
    ((hc.comp continuousAt_snd).clm_apply continuousAt_fst).norm
  have hu : ∀ᶠ z : P × X in 𝓝 (p,x), a < ‖f z.2 z.1‖ :=
    continuousAt_const.eventually_lt he (half_lt_self (norm_pos_iff.mpr hne))
  refine ⟨{z | a < ‖f z.2 z.1‖},hu,1,one_pos,?_⟩
  filter_upwards [tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const ha] with t ht
  intro q _
  have hh : {y | a < ‖f y q‖ ∧ ‖f y q‖ ≤ exp (-t)} = ∅ := by
    ext y
    exact iff_of_false (fun h => (h.1.trans_le h.2).asymm ht) id
  change μ.real {y | a < ‖f y q‖ ∧ ‖f y q‖ ≤ exp (-t)} ≤ _
  rw [hh,measureReal_empty]
  exact (exp_pos _).le

variable [IsFiniteMeasure μ]

theorem Controls.mono {U V : Set (P × X)} (h : Controls μ f V) (hs : U ⊆ V) :
    Controls μ f U := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with t ht
  intro p hp
  apply le_trans _ (ht p hp)
  exact measureReal_mono (fun _ hx => ⟨hs hx.1,hx.2⟩)

theorem Controls.union {U V : Set (P × X)} (h : Controls μ f U) (g : Controls μ f V) :
    Controls μ f (U ∪ V) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  obtain ⟨c,hc,hc'⟩ := add_decay ha hb
  refine ⟨c,hc,?_⟩
  filter_upwards [h,g,hc'] with t ht gt ht'
  intro p hp
  refine le_trans ?_ ((add_le_add (ht p hp) (gt p hp)).trans ht')
  apply le_trans _ (measureReal_union_le _ _)
  exact measureReal_mono (fun _ hx => hx.1.elim (fun hu => Or.inl ⟨hu,hx.2⟩)
    (fun hv => Or.inr ⟨hv,hx.2⟩))

theorem compact_bound [TopologicalSpace X] {K : Set (P × X)} (hK : IsCompact K)
    (h : ∀ z ∈ K, ∃ U ∈ 𝓝 z, Controls μ f U) : Controls μ f K := by
  classical
  choose U hU h' using h
  obtain ⟨s,hs⟩ := hK.elim_nhds_subcover' U hU
  apply Controls.mono _ hs
  clear hs
  induction s using Finset.induction_on with
  | empty => simpa using (empty_bound (μ := μ) (f := f))
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h' i i.2).union ih

end ResonantClocks.Sublevel
