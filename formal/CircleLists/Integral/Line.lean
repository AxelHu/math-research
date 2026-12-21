import CircleLists.Integral.Fibre

/-! Off-diagonal comparison with genuine L² line tests. -/
noncomputable section
open MeasureTheory Finset
open scoped ComplexConjugate
namespace CircleLists.Integral

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {f : I → X → ℂ} {g : I → Y → ℂ} {P : I → X × Y → ℂ} {m : I → ℕ}

def LineBound (μ : Measure X) (ν : Measure Y) (H : X × Y → ℂ) (u : ℝ) : Prop :=
  ∀ (a : X → ℂ) (b : Y → ℂ), Square μ a → Square ν b →
    (∫ z, (H z * a z.1 * b z.2).re ∂μ.prod ν) ≤
      u * (Real.sqrt (energy μ a) * Real.sqrt (energy ν b))

variable [Fintype I] [Nonempty I]

theorem offdiag {K : X × Y → I → I → ℝ}
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i)) (i j : I) {u : ℝ}
    (h : LineBound μ ν (difference P K i j) u) :
    entry (μ.prod ν) (product (density f) (density g)) K (test P f g) i j ≤
      u * (Real.sqrt (energy μ (pair f i j)) * Real.sqrt (energy ν (pair g i j))) := by
  refine le_trans ?_ (h (pair f i j) (pair g i j) (square_pair hf i j) (square_pair hg i j))
  unfold entry coeff
  refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_))
  have he :
      difference P K i j z * pair f i j z.1 * pair g i j z.2 =
      (K z i j : ℂ) * (test P f g i z * conj (test P f g j z)) /
      (product (density f) (density g) z : ℂ) := by
    simp only [test, difference, pair, product, map_mul, Complex.ofReal_mul, div_eq_mul_inv,
      mul_inv_rev]
    ring
  dsimp only
  rw [he, Complex.div_ofReal_re, Complex.re_ofReal_mul]
  ring

theorem weight_mass
    (hm : μ.real Set.univ ≤ 1) (hn : ν.real Set.univ ≤ 1)
    (hf : ∀ i, Square μ (f i)) (hg : ∀ i, Square ν (g i))
    (hh : ∑ i, energy μ (f i) ≤ (Fintype.card I : ℝ))
    (hb : ∀ i, energy ν (g i) ≤ 1) :
    (∫ z, product (density f) (density g) z ∂μ.prod ν) ≤ 4 := by
  have hsum : ∑ i, energy ν (g i) ≤ (Fintype.card I : ℝ) :=
    calc
      _ ≤ ∑ _ : I, (1 : ℝ) := sum_le_sum fun i _ => hb i
      _ = _ := by simp
  unfold product
  rw [integral_prod_mul (density f) (density g)]
  have hpos : 0 ≤ ∫ y, density g y ∂ν := integral_nonneg fun _ => (density_pos _ _).le
  have he := mul_le_mul (density_total hm hf hh) (density_total hn hg hsum)
    hpos (by norm_num)
  linarith only [he]

end CircleLists.Integral
