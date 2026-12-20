import ConditionalPowers.OriginalReturnDictionary
import ConditionalPowers.OriginalReturnRestricted

/-! The marginal systems in the upper bound of Resonant clocks §7.
The time budget and auxiliary words are fixed before the depth, sample
points, and strictly positive sample probabilities are specified. -/

noncomputable section
open Set Real MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalReturnClass OriginalReturnWeights

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Sources F)

structure Samples (C t : ℝ) (n : S.I → ℕ) (aux : ∀ i, Fin (n i+1) → Block (S.arm i))
    {m : ℕ} (x : Fin m → S.Product) (p : Fin m → ℝ) where
  word : ∀ i, Fin (n i+m+1) → Block (S.arm i)
  dict : ∀ i, Dictionary (S.arm i) C t (aux i) (fun b => x b i) (word i)
  law : ∀ i, Measure (Fin (n i+m+1))
  [prob : ∀ i, IsProbabilityMeasure (law i)]
  positive : ∀ i a, 0 < law i {a}
  masses : ∀ i a, law i {tags (n i) m a} = ENNReal.ofReal (weight (n i) p t a)

attribute [instance] Samples.prob

theorem marginal_systems :
    ∃ C : ℝ, 0 < C ∧ ∃ n : S.I → ℕ, ∃ aux : ∀ i, Fin (n i+1) → Block (S.arm i),
      (∀ i, Ready (S.arm i) C (aux i)) ∧
      ∀ t : ℝ, 1 < t → ∀ m : ℕ, ∀ x : Fin m → S.Product,
        (∀ b i, x b i ∈ carrier (S.arm i)) →
        ∀ p : Fin m → ℝ, (∀ b, 0 < p b) → ∑ b, p b = 1 →
          Nonempty (S.Samples C t n aux x p) := by
  choose c n aux hc using fun i => ready (S.arm i) (S.classwise i)
  obtain ⟨M,hM⟩ := Finite.bddAbove_range c
  let C := max M 1
  have h (i) : Ready (S.arm i) C (aux i) :=
    (hc i).weaken ((hM (mem_range_self i)).trans (le_max_left _ _))
  refine ⟨C,zero_lt_one.trans_le (le_max_right _ _),n,aux,h,?_⟩
  intro t ht m x hx p hp hs
  choose w hw using fun i => dictionary (S.arm i) (h i) (zero_lt_one.trans ht)
    (fun b => hx b i)
  choose q hq hq' he using fun i => distribution (n i) ht hp hs
  letI : ∀ i, IsProbabilityMeasure (q i) := hq
  exact ⟨⟨w,hw,q,hq',he⟩⟩

namespace Samples

variable {S} {C t : ℝ} {n : S.I → ℕ} {aux : ∀ i, Fin (n i+1) → Block (S.arm i)}
    {m : ℕ} {x : Fin m → S.Product} {p : Fin m → ℝ}
    (B : S.Samples C t n aux x p)

def family : S.Family S.labels where
  size i := n i + m
  word := B.word
  ok i := (B.dict i).enough.1
  reflect i := (B.dict i).enough.2.1
  span i := sufficient_span _ _ (B.dict i).enough
  p := B.law
  positive := B.positive

theorem admissible : S.Admissible B.family := fun i => (B.dict i).enough.2.2.2

theorem auxiliary_mass (i : S.I) (a : Fin (n i+1)) :
    B.family.p i {tags (n i) m (.inl a)} = ENNReal.ofReal ((1/t)/(n i+1)) :=
  B.masses i (.inl a)

theorem sample_mass (i : S.I) (b : Fin m) :
    B.family.p i {tags (n i) m (.inr b)} = ENNReal.ofReal ((1-1/t)*p b) :=
  B.masses i (.inr b)

end Samples
end ConditionalPowers.OriginalReturnProducts.Sources
