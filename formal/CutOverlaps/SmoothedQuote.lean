import CutOverlaps.Quote

/-! If a desired history can be read on an arbitrary good set,
one representative per available row suffices. The fallback
cost applies on the complement and the budget is uniform. -/

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y R : Cells Ω} {B : Set Ω} {δ : ℝ}

def sample (B : Set Ω) (Y : Cells Ω) (x : Ω) : Ω :=
  if h : (B ∩ Y.atPoint x).Nonempty then h.choose else x

theorem sample_good {x : Ω} (hx : x ∈ B) : sample B Y x ∈ B ∩ Y.atPoint x := by
  have live : (B ∩ Y.atPoint x).Nonempty := ⟨x,hx,Y.mem x⟩
  rw [sample,dif_pos live]
  exact live.choose_spec

def forecast (μ : Measure Ω) (Y R : Cells Ω) (B : Set Ω) (δ : ℝ)
    (x : Ω) (U : Set Ω) : ℝ :=
  if (B ∩ Y.atPoint x).Nonempty then fraction μ R U (sample B Y x) + δ else δ

def ask (μ : Measure Ω) (X Y R : Cells Ω) (B : Set Ω) (δ : ℝ) (x : Ω) :=
  bits (forecast μ Y R B δ x (X.atPoint x))

omit [IsFiniteMeasure μ] in
theorem forecast_constant {x y : Ω} (hy : y ∈ Y.atPoint x) :
    forecast μ Y R B δ y = forecast μ Y R B δ x := by
  funext U
  by_cases live : (B ∩ Y.atPoint x).Nonempty
  · simp [forecast,sample,Y.stable hy,live]
  simp [forecast,Y.stable hy,live]

omit [IsFiniteMeasure μ] in
theorem forecast_floor (x : Ω) (U : Set Ω) :
    δ ≤ forecast μ Y R B δ x U := by
  unfold forecast
  split
  · exact le_add_of_nonneg_left (fraction_nonneg _ _ _ _)
  exact le_rfl

theorem Quote.guess (X Y R : Cells Ω) (B : Set Ω) (hd : 0 < δ) :
    Quote μ X Y (1+X.parts.card*δ) (ask μ X Y R B δ) := by
  constructor
  · intro x y hy
    rw [ask,ask,X.stable hy.2,forecast_constant hy.1]
  intro x
  refine ⟨forecast μ Y R B δ x,fun U => hd.le.trans (forecast_floor x U),?_,?_⟩
  · by_cases live : (B ∩ Y.atPoint x).Nonempty
    · simp only [forecast,if_pos live,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      exact add_le_add (fraction_sum _ _ _ _) le_rfl
    simp only [forecast,if_neg live,Finset.sum_const,nsmul_eq_mul]
    exact le_add_of_nonneg_left zero_le_one
  intro y hy _
  rw [ask,forecast_constant hy]
  exact (code_bits (hd.trans_le (forecast_floor _ _))).le

end CutOverlaps.Cells
