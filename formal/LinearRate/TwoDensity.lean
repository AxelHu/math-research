import LinearRate.TwoAtoms

/-! Rank two transports the internal law by the multiplier one minus
the crossing degree. We prove this identity on bounded measurable
tests, then apply it to the two crossing coordinates separately. -/

noncomputable section

namespace LinearRate.RankTwo

open AnalyticSpectrum.Uncross MeasureTheory Filter

variable {X : Type*} [Lattice X] [MeasurableSpace X] (μ : ProbabilityMeasure X)

omit [MeasurableSpace X] in
theorem row_bit (x : X) :
    (fun y => bit (crossings X) (x,y)) = bit (neighbors Set.univ x) := by
  funext y
  by_cases h : (x,y) ∈ crossings X <;> simp [bit, neighbors, h]

theorem row_mean (hm : MeasurableSet (crossings X)) (x : X) :
    (∫ y, bit (crossings X) (x,y) ∂(μ : Measure X)) = degree μ Set.univ x := by
  rw [row_bit, bit_mass (neighbors_measurable hm MeasurableSet.univ x)]
  rfl

omit [MeasurableSpace X] in
theorem flip_bit (z : X × X) : bit (crossings X) z.swap = bit (crossings X) z := by
  have hh : z.swap ∈ crossings X ↔ z ∈ crossings X := not_congr or_comm
  by_cases h : z ∈ crossings X
  · rw [bit, Set.indicator_of_mem (hh.mpr h), Set.indicator_of_mem h]
  rw [bit, Set.indicator_of_notMem (mt hh.mp h), Set.indicator_of_notMem h]

theorem bit_nonneg {Y : Type*} (E : Set Y) (x : Y) : 0 ≤ bit E x :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem bit_le {Y : Type*} (E : Set Y) (x : Y) : bit E x ≤ 1 := by
  by_cases h : x ∈ E
  · rw [bit, Set.indicator_of_mem h]
  rw [bit, Set.indicator_of_notMem h]
  exact zero_le_one

theorem degree_mean (hm : MeasurableSet (crossings X)) :
    (∫ x, degree μ Set.univ x ∂(μ : Measure X)) = prob μ := by
  have hh := crossingMass_univ μ hm
  rw [crossingMass, Measure.restrict_univ] at hh
  exact hh

variable [OrderTop X] (D : Dimension X) (op : Operations X)

omit [MeasurableSpace X] in
theorem internal_change (h : D.dim ⊤ = 2) (f : X → ℝ)
    (ho : ∀ x ∉ interiorSet D, f x = 0) (z : X × X) :
    change f z = -(bit (crossings X) z * f z.1 + bit (crossings X) z.swap * f z.swap.1) := by
  rw [flip_bit]
  by_cases hc : z ∈ crossings X
  · have hh := data D h (x := z.1) (y := z.2) hc
    rw [change, ho _ hh.2.2.1, ho _ hh.2.2.2, bit, Set.indicator_of_mem hc,
      one_mul, one_mul, zero_add, zero_sub]
    rfl
  rw [bit, Set.indicator_of_notMem hc, zero_mul, zero_mul, zero_add, neg_zero]
  have hh : z.1 ≤ z.2 ∨ z.2 ≤ z.1 := not_not.mp hc
  rcases hh with hl | hr
  · simp [change, inf_eq_left.mpr hl, sup_eq_right.mpr hl]
  simp [change, inf_eq_right.mpr hr, sup_eq_left.mpr hr, add_comm]

theorem density (hd : Measurable D.dim) (h : D.dim ⊤ = 2) (f : X → ℝ)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hu : ∀ x, f x ≤ 1)
    (ho : ∀ x ∉ interiorSet D, f x = 0) :
    (∫ x, f x ∂(op.uncross μ : Measure X)) = ∫ x, f x * keep μ x ∂(μ : Measure X) := by
  have hm := D.measurable_crossings op hd
  have ht : Test f := fun ν _ => bounded_integrable hf hn hu ν
  let g := fun z : X × X => bit (crossings X) z * f z.1
  have hg : Integrable g (pairLaw μ) := by
    have hm' : Measurable g := (measurable_const.indicator hm).mul (hf.comp measurable_fst)
    exact bounded_integrable hm' (fun z => mul_nonneg (bit_nonneg _ _) (hn z.1))
      (fun z => mul_le_one₀ (bit_le _ _) (hn z.1) (hu z.1)) _
  have hg' : Integrable (fun z => g z.swap) (pairLaw μ) := hg.swap
  have hdg : Integrable (fun x => f x * degree μ Set.univ x) (μ : Measure X) :=
    bounded_integrable (hf.mul (degree_measurable μ hm MeasurableSet.univ))
      (fun x => mul_nonneg (hn x) (degree_nonneg μ x))
      (fun x => mul_le_one₀ (hu x) (degree_nonneg μ x) (degree_le μ x)) _
  have he : (∫ z, g z ∂pairLaw μ) = ∫ x, f x * degree μ Set.univ x ∂(μ : Measure X) := by
    rw [pairLaw, integral_prod _ hg]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change (∫ y, bit (crossings X) (x,y) * f x ∂(μ : Measure X)) = _
    rw [integral_mul_const, row_mean μ hm, mul_comm]
  have hs : (∫ z, g z.swap ∂pairLaw μ) = ∫ z, g z ∂pairLaw μ := integral_prod_swap g
  have hh := (op.change_formula μ ht).2
  have hc (z : X × X) : change f z = -(g z + g z.swap) := internal_change D h f ho z
  change (∫ z, change f z ∂pairLaw μ) = _ at hh
  simp_rw [hc] at hh
  rw [integral_neg, integral_add hg hg', hs, he] at hh
  have hr (x : X) : f x * keep μ x = f x - f x * degree μ Set.univ x := by
    unfold keep
    ring
  simp_rw [hr]
  rw [integral_sub (ht _) hdg]
  linarith only [hh]

theorem point_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    {x : X} (hx : x ∈ interiorSet D) :
    point (op.uncross μ) x = point μ x * (1 - internal D μ + point μ x) := by
  haveI := D.measurable_singletons (D.measurable_crossings op hd) hd
  have hs := measurableSet_singleton x
  have ho (y : X) (hy : y ∉ interiorSet D) : bit {x} y = 0 :=
    Set.indicator_of_notMem (show y ∉ ({x} : Set X) from fun he => hy ((show y = x from he).symm ▸ hx)) _
  have hh := density μ D op hd h (bit {x}) (measurable_const.indicator hs)
    (bit_nonneg {x}) (bit_le {x}) ho
  have he (y : X) : bit {x} y * keep μ y = bit {x} y * keep μ x := by
    by_cases hy : y = x
    · rw [hy]
    rw [bit, Set.indicator_of_notMem (show y ∉ ({x} : Set X) from hy), zero_mul, zero_mul]
  change (∫ y, bit {x} y ∂(op.uncross μ : Measure X)) =
    ∫ y, bit {x} y * keep μ y ∂(μ : Measure X) at hh
  simp_rw [he] at hh
  rw [integral_mul_const, bit_mass hs, bit_mass hs, keep, degree_eq D op μ hd h hx] at hh
  rw [show 1 - (internal D μ - point μ x) = 1 - internal D μ + point μ x by ring] at hh
  exact hh

theorem internal_step (hd : Measurable D.dim) (h : D.dim ⊤ = 2) :
    internal D (op.uncross μ) = internal D μ - prob μ := by
  have hs := interior_measurable D hd
  have hm := D.measurable_crossings op hd
  have ho (x : X) (hx : x ∉ interiorSet D) : bit (interiorSet D) x = 0 :=
    Set.indicator_of_notMem hx _
  have hh := density μ D op hd h (bit (interiorSet D)) (measurable_const.indicator hs)
    (bit_nonneg _) (bit_le _) ho
  have he (x : X) : bit (interiorSet D) x * keep μ x =
      bit (interiorSet D) x - degree μ Set.univ x := by
    by_cases hx : x ∈ interiorSet D
    · rw [bit, Set.indicator_of_mem hx, one_mul]
      rfl
    rw [ho x hx, zero_mul, degree_zero D μ h hx, sub_zero]
  have hi : Integrable (bit (interiorSet D)) (μ : Measure X) := (integrable_const _).indicator hs
  simp_rw [he] at hh
  rw [integral_sub hi (degree_integrable μ hm MeasurableSet.univ), degree_mean μ hm,
    bit_mass hs, bit_mass hs] at hh
  exact hh

end LinearRate.RankTwo
