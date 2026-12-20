import ConditionalPowers.OriginalReturnProducts
import ConditionalPowers.OriginalReturnAlphabet
import Mathlib.Probability.Distributions.Uniform

/-! Weighted alphabets of actual synchronized returns. Finite lists can
include repeated words, and arbitrary strictly positive probabilities
are allowed. Reflection rules out an accidental merging of two clocks. -/

noncomputable section
open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalBareSource OriginalReturnClass OriginalCanonicalCodes
open ResonantClocks.Resonance

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

structure Family (χ : S.Labels) where
  size : S.I → ℕ
  word : ∀ i, Fin (size i + 1) → Block (S.arm i)
  ok : ∀ i, range (word i) ⊆ neutral (S.arm i) (χ.read i)
  reflect : ∀ i, Reflects (S.arm i) (range (word i))
  span : ∀ i, affineSpan ℝ (range (code (blockLinear (word i)) (blockShift (word i)))) = ⊤
  p : ∀ i, Measure (Fin (size i + 1))
  [prob : ∀ i, IsProbabilityMeasure (p i)]
  positive : ∀ i a, 0 < p i {a}

attribute [instance] Family.prob

theorem enlarge (χ : S.Labels) (D : ∀ i, Set (Block (S.arm i)))
    (fin : ∀ i, (D i).Finite) (ok : ∀ i, D i ⊆ neutral (S.arm i) (χ.read i)) :
    ∃ B : S.Family χ, ∀ i, D i ⊆ range (B.word i) := by
  choose n w keep hw hr hs using fun i => alphabet (S.arm i) (S.classwise i) (χ.read i)
    (fin i) (ok i)
  let p := fun i => (PMF.uniformOfFintype (Fin (n i+1))).toMeasure
  letI : ∀ i, IsProbabilityMeasure (p i) := by intro i; dsimp [p]; infer_instance
  have hp : ∀ i a, 0 < p i {a} := by
    intro i a
    dsimp [p]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
    exact ENNReal.inv_pos.mpr (by finiteness)
  exact ⟨⟨n,w,hw,hr,hs,p,hp⟩,keep⟩

def Separated : Prop :=
  ∀ i j : S.I, i ≠ j →
    ¬ ∀ a b x y, Ratio ((S.arm i).d a x) ((S.arm j).d b y)

variable {S} {χ : S.Labels}

namespace Family
variable (B : S.Family χ)

theorem distinct (sep : S.Separated) {i j : S.I} (h : i ≠ j) :
    ¬ ∀ x y, Ratio (B.word i x).time (B.word j y).time := by
  intro hr
  apply sep i j h
  intro a b x y
  apply B.reflect i _ _ a x
  rintro _ ⟨r,rfl⟩
  apply Ratio.symm
  apply B.reflect j _ _ b y
  rintro _ ⟨s,rfl⟩
  exact (hr r s).symm

def bare : Bare F where
  J := S.I
  A i := Fin (B.size i + 1)
  T i := Space (S.arm i)
  p := B.p
  positive := B.positive
  L i := blockLinear (B.word i)
  b i := blockShift (B.word i)
  ratio i := blockRatio (B.word i)
  pos _ _ := exp_pos _
  small i a := exp_lt_one_iff.mpr (neg_neg_of_pos (B.word i a).pos)
  similarity i := blockScale (B.word i)
  span := B.span
  e := S.e

theorem raw_inside (z : ∀ i, ℕ → B.bare.base.A i) :
    B.bare.base.e (RealStopGeometry.eval B.bare.base.E z) ∈ S.X := by
  refine ⟨fun i => code (blockLinear (B.word i)) (blockShift (B.word i)) (z i),?_,rfl⟩
  exact fun i => block_inside (B.word i) (mem_range_self _)

end Family
end ConditionalPowers.OriginalReturnProducts.Sources
