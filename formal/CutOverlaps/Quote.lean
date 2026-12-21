import CutOverlaps.Fraction

/-! A finite conditional forecast. The inequality is required
only on rows of positive joint mass. In particular exact
conditional information may retain its convention on null rows. -/

noncomputable section
open Set MeasureTheory
namespace CutOverlaps.Cells

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X Y R : Cells Ω}
    {f : Ω → ℝ} {M : ℝ}

def codeWeight (r : ℝ) := Real.exp (-(r * Real.log 2))

theorem code_bits {q : ℝ} (hq : 0 < q) : codeWeight (bits q) = q := by
  rw [codeWeight,bits,div_mul_cancel₀ _ log_two_pos.ne',neg_neg,Real.exp_log hq]

theorem code_pos (r : ℝ) : 0 < codeWeight r := Real.exp_pos _

def payoff (μ : Measure Ω) (X Y : Cells Ω) (f : Ω → ℝ) (x : Ω) :=
  Real.exp ((score μ univ X Y x - f x)*Real.log 2)

structure Quote (μ : Measure Ω) (X Y : Cells Ω) (M : ℝ) (f : Ω → ℝ) : Prop where
  seen : (Y.pair X).Known f
  priced : ∀ x, ∃ q : Set Ω → ℝ, (∀ U, 0 ≤ q U) ∧
    (∑ U ∈ X.parts, q U) ≤ M ∧
    ∀ y ∈ Y.atPoint x, 0 < μ.real ((Y.pair X).atPoint y) → codeWeight (f y) ≤ q (X.atPoint y)

theorem Quote.known (h : Quote μ X Y M f) : (Y.pair X).Known (payoff μ X Y f) :=
  ((Known.score μ X Y).sub h.seen).comp (fun t => Real.exp (t*Real.log 2))

variable [IsFiniteMeasure μ]

theorem Quote.exact_row (μ : Measure Ω) [IsFiniteMeasure μ] (X : Cells Ω)
    (r : Y.refines R) : Quote μ X Y 1 (score μ univ X R) := by
  refine ⟨(Known.score μ X R).mono (((Y.fst X).trans r).pair (Y.snd X)),?_⟩
  intro x
  refine ⟨fun U => fraction μ R U x,fun _ => fraction_nonneg _ _ _ _,fraction_sum _ _ _ _,?_⟩
  intro y hy pos
  have good := pos.trans_le (measureReal_mono
    (show (Y.pair X).atPoint y ⊆ (R.pair X).atPoint y from inter_subset_inter (r y) Subset.rfl))
  have live := good.trans_le (measureReal_mono (R.fst X y))
  rw [score_chance μ X R good,code_bits (show 0 < chance μ X R y from div_pos good live),chance]
  exact (fraction_known μ R _ x y (r x hy)).le

theorem positive_payment {x : Ω} (pos : 0 < μ.real ((Y.pair X).atPoint x)) :
    μ.real ((Y.pair X).atPoint x) * payoff μ X Y f x =
      μ.real (Y.atPoint x) * codeWeight (f x) := by
  have live := pos.trans_le (measureReal_mono (Y.fst X x))
  have eq : codeWeight (score μ univ X Y x) =
      μ.real ((Y.pair X).atPoint x) / μ.real (Y.atPoint x) := by
    rw [score_chance μ X Y pos]
    exact code_bits (div_pos pos live)
  rw [payoff,sub_mul,show ∀ a b : ℝ, Real.exp (a-b) = Real.exp (-b)/Real.exp (-a)
    from fun a b => by rw [←Real.exp_sub]; congr 1; ring]
  change _ * (codeWeight (f x) / codeWeight (score μ univ X Y x)) = _
  rw [eq]
  field_simp

end CutOverlaps.Cells
