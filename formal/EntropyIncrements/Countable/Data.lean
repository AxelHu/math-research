import EntropyIncrements.Countable.Budget
import EntropyIncrements.Countable.Boxes
import EntropyIncrements.Embedding.CountableSignal
import EntropyIncrements.Coordinate

/-!
# Realization of the comparison hypotheses for countable products

No moment assumption is made on the signals. Their labels are sampled
independently with the specified masses, and the entropy of each label
law is finite. The resulting profile for every block has a continuously
differentiable score norm.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {Ω : I → Type*} {w : ∀ i, Ω i → ℝ}
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))

include hw hs he

theorem real_product_data (X : ∀ i, Ω i → ℝ) (block : J → Finset I) (lam : J → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) :
    ∃ D : RealData lam (subsetEntropy w X univ) (fun j => subsetEntropy w X (block j)),
      ContDiff ℝ 1 D.full.M ∧ ∀ j, ContDiff ℝ 1 (D.part j).M := by
  choose s hne hmono hcov using fun i => mass_exhaustion (hw i) (hs i)
  let v := fun n i => cutWeight (w i) (s i n)
  let Z := fun n i (a : ↥(s i n)) => X i a.1
  have hv (n : ℕ) (i : I) : ∀ a, 0 < v n i a := cutWeight_pos (hw i) (s i n)
  have ht (n : ℕ) (i : I) : ∑ a, v n i a = 1 := cutWeight_sum (hw i) (hne i n)
  let d := fun n => productData (hv n) (ht n) (Z n) block lam hlam hpack
  have hQ (n : ℕ) (j : J) (t : ℝ) : (d n).Q j t ≤ 1 :=
    projectedVar_bound (hv n) (ht n) (block j) (blockSum (Z n) univ) t
  choose P _ hdiff hlim using block_profile_limit hw hs he hne hmono hcov X
  obtain ⟨D,hD,hZ⟩ := limit_data d hQ (P univ) (fun j => P (block j))
    (hlim univ) (fun j => hlim (block j))
  refine ⟨D, ?_, ?_⟩
  · rw [hD]
    exact hdiff univ
  · rw [hZ]
    exact fun j => hdiff (block j)

variable {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]

theorem countable_product_data (X : ∀ i, Ω i → G) (block : J → Finset I) (lam : J → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) :
    ∃ D : RealData lam (subsetEntropy w X univ) (fun j => subsetEntropy w X (block j)),
      ContDiff ℝ 1 D.full.M ∧ ∀ j, ContDiff ℝ 1 (D.part j).M := by
  letI : ∀ i, Countable (Ω i) := fun i => countable_labels (hw i) (hs i)
  obtain ⟨Z, hZ⟩ := countable_real_signal_entropy X
  have e : subsetEntropy w X = subsetEntropy w Z := funext (hZ w)
  rw [e]
  exact real_product_data hw hs he Z block lam hlam hpack

end EntropyIncrements.Gauss
