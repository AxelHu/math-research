import LinearRate.Cuts

/-! Interior mass and two estimates for its loss under uncrossing.
These estimates take care of the short strips in ranks two to four. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable {X : Type*} [Lattice X] (D : Dimension X)

variable [OrderTop X]

def interiorSet : Set X := {x | 0 < D.dim x ∧ D.dim x < D.dim ⊤}

def output (z : X × X) : ℝ :=
  bit (interiorSet D) (z.1 ⊓ z.2) + bit (interiorSet D) (z.1 ⊔ z.2)

theorem interior_pair (z : X × X) :
    deficit D z.1 z.2 ≤ ((D.dim ⊤ / 2 : ℕ) : ℝ) *
      bit (interiorSet D ×ˢ interiorSet D) z := by
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  have ha := D.strict.monotone (show z.1 ⊓ z.2 ≤ z.1 from inf_le_left)
  have hb := D.strict.monotone (show z.1 ⊓ z.2 ≤ z.2 from inf_le_right)
  have hc := D.strict.monotone (show z.1 ≤ z.1 ⊔ z.2 from le_sup_left)
  have hd := D.strict.monotone (show z.2 ≤ z.1 ⊔ z.2 from le_sup_right)
  unfold deficit Dimension.cut Dimension.rankR
  by_cases h : z ∈ interiorSet D ×ˢ interiorSet D
  · rw [bit, Set.indicator_of_mem h, mul_one]
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show min (D.dim z.1) (D.dim z.2) ≤ D.dim ⊤ / 2 +
      D.dim (z.1 ⊓ z.2) by omega)
  rw [bit, Set.indicator_of_notMem h, mul_zero]
  simp only [interiorSet, Set.mem_prod, Set.mem_setOf_eq] at h
  apply sub_nonpos.mpr
  exact Nat.cast_le.mpr (by omega)

theorem output_bounds (z : X × X) :
    2 * deficit D z.1 z.2 + output D z ≤ (D.dim ⊤ : ℝ) ∧
      deficit D z.1 z.2 + output D z ≤ ((D.dim ⊤ / 2 : ℕ) : ℝ) + 1 := by
  have ht := dim_lt_top_succ D (z.1 ⊔ z.2)
  have hm := D.modular z.1 z.2
  have ha := D.strict.monotone (show z.1 ⊓ z.2 ≤ z.1 from inf_le_left)
  have hb := D.strict.monotone (show z.1 ⊓ z.2 ≤ z.2 from inf_le_right)
  let n : ℕ := (if 0 < D.dim (z.1 ⊓ z.2) ∧ D.dim (z.1 ⊓ z.2) < D.dim ⊤ then 1 else 0) +
    (if 0 < D.dim (z.1 ⊔ z.2) ∧ D.dim (z.1 ⊔ z.2) < D.dim ⊤ then 1 else 0)
  have he : output D z = (n:ℝ) := by
    simp only [output, n, bit, Set.indicator, interiorSet, Set.mem_setOf_eq]
    split_ifs <;> norm_num
  have h1 : 2 * min (D.dim z.1) (D.dim z.2) + n ≤ D.dim ⊤ + 2 * D.dim (z.1 ⊓ z.2) := by
    unfold n
    split_ifs <;> omega
  have h2 : min (D.dim z.1) (D.dim z.2) + n ≤ D.dim ⊤ / 2 + 1 + D.dim (z.1 ⊓ z.2) := by
    unfold n
    split_ifs <;> omega
  have h1' : 2 * ((min (D.dim z.1) (D.dim z.2) : ℕ) : ℝ) + n ≤
      (D.dim ⊤ : ℝ) + 2 * D.dim (z.1 ⊓ z.2) := by exact_mod_cast h1
  have h2' : ((min (D.dim z.1) (D.dim z.2) : ℕ) : ℝ) + n ≤
      ((D.dim ⊤ / 2 : ℕ) : ℝ) + 1 + D.dim (z.1 ⊓ z.2) := by exact_mod_cast h2
  rw [he]
  unfold deficit Dimension.cut Dimension.rankR
  constructor <;> linarith only [h1', h2']

variable [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

def internal : ℝ := (μ : Measure X).real (interiorSet D)

theorem internal_nonneg : 0 ≤ internal D μ := ENNReal.toReal_nonneg

theorem interior_measurable (hd : Measurable D.dim) : MeasurableSet (interiorSet D) :=
  (measurableSet_lt measurable_const hd).inter (measurableSet_lt hd measurable_const)

include op in
theorem potential_internal (hd : Measurable D.dim) :
    potential D μ ≤ ((D.dim ⊤ / 2 : ℕ) : ℝ) * internal D μ ^ 2 := by
  have hi := bounded_integrable (joint_deficit D op hd)
    (fun z => deficit_nonneg D z.1 z.2) (fun z => deficit_le D z.1 z.2) (pairLaw μ)
  have hs := (interior_measurable D hd).prod (interior_measurable D hd)
  have hb : Integrable (bit (interiorSet D ×ˢ interiorSet D)) (pairLaw μ) :=
    (integrable_const _).indicator hs
  have hh := integral_mono hi (hb.const_mul ((D.dim ⊤ / 2 : ℕ) : ℝ)) (interior_pair D)
  rw [integral_const_mul, bit_mass hs, pairLaw, measureReal_prod_prod, ← sq] at hh
  rw [potential_eq D op μ hd]
  exact hh

theorem internal_loss (hd : Measurable D.dim) :
    2 * potential D μ + 2 * internal D (op.uncross μ) ≤ (D.dim ⊤ : ℝ) ∧
      potential D μ + 2 * internal D (op.uncross μ) ≤ ((D.dim ⊤ / 2 : ℕ) : ℝ) + 1 := by
  have hi := bounded_integrable (joint_deficit D op hd)
    (fun z => deficit_nonneg D z.1 z.2) (fun z => deficit_le D z.1 z.2) (pairLaw μ)
  have hs := interior_measurable D hd
  have ho : Integrable (output D) (pairLaw μ) :=
    (bit_integrable hs (pairLaw μ) op.meet).add (bit_integrable hs (pairLaw μ) op.join)
  have he : (∫ z, output D z ∂pairLaw μ) = 2 * internal D (op.uncross μ) :=
    halfImages_integral hs (pairLaw μ) op.meet op.join
  have hv : (∫ z, deficit D z.1 z.2 ∂pairLaw μ) = potential D μ := (potential_eq D op μ hd).symm
  have h1 : (∫ z, 2 * deficit D z.1 z.2 + output D z ∂pairLaw μ) ≤
      ∫ _z, (D.dim ⊤ : ℝ) ∂pairLaw μ :=
    integral_mono ((hi.const_mul 2).add ho) (integrable_const _) fun z => (output_bounds D z).1
  have h2 : (∫ z, deficit D z.1 z.2 + output D z ∂pairLaw μ) ≤
      ∫ _z, ((D.dim ⊤ / 2 : ℕ) : ℝ) + 1 ∂pairLaw μ :=
    integral_mono (hi.add ho) (integrable_const _) fun z => (output_bounds D z).2
  rw [integral_add (hi.const_mul 2) ho, integral_const_mul, hv, he, integral_const,
    probReal_univ, one_smul] at h1
  rw [integral_add hi ho, hv, he, integral_const, probReal_univ, one_smul] at h2
  exact ⟨h1, h2⟩

end LinearRate
