import EntropySecondOrder.BlockEstimate
import EntropySecondOrder.BaseBound
import EntropyIncrements.ProductPower

/-!
# Fractional packings

For a product of countable laws, truncate input labels on growing
rectangles and use the same rectangles for all the partial sums. On
each rectangle the projection budget is the usual product variance
bound. No convergence of individual projection budgets is needed here.
-/

noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology

namespace EntropySecondOrder
open EntropyIncrements EntropyIncrements.Gauss

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {Ω : I → Type*} {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {w : ∀ i, Ω i → ℝ} (X : ∀ i, Ω i → G)

theorem finite_real_splice [∀ i, Fintype (Ω i)]
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (Z : ∀ i, Ω i → ℝ)
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    {c : ℝ} (hc : 63 ≤ c) :
    (∑ j, lam j * splice c (exp (entropy (Gauss.weight w) (blockSum Z (block j))))) ≤
      splice c (exp (entropy (Gauss.weight w) (blockSum Z univ))) :=
  splice_power (productData hw hs Z block lam hlam hpack)
    (fun j => Block.estimate hw hs Z (block j)) hc

theorem finite_splice [∀ i, Fintype (Ω i)]
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)
    {c : ℝ} (hc : 63 ≤ c) :
    (∑ j, lam j * splice c (exp (discreteEntropy (Gauss.weight w)
      (fun a => ∑ i ∈ block j, X i (a i))))) ≤
      splice c (exp (discreteEntropy (Gauss.weight w) (fun a => ∑ i, X i (a i)))) := by
  obtain ⟨Z,_,hZ⟩ := exists_real_signal_entropy X
  simp_rw [hZ w]
  exact finite_real_splice hw hs Z block lam hlam hpack hc

variable (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)

include hw hs he hlam hpack

/-- Arbitrary countable labels with finite label entropy. -/
theorem fractional_splice {c : ℝ} (hc : 63 ≤ c) :
    (∑ j, lam j * splice c (exp (subsetEntropy w X (block j)))) ≤
      splice c (exp (subsetEntropy w X univ)) := by
  choose s hne hmono hcov using fun i => mass_exhaustion (hw i) (hs i)
  let v := fun n i => cutWeight (w i) (s i n)
  let Z := fun n i (a : ↥(s i n)) => X i a.1
  have hv (n : ℕ) (i : I) : ∀ a, 0 < v n i a := cutWeight_pos (hw i) (s i n)
  have ht (n : ℕ) (i : I) : ∑ a, v n i a = 1 := cutWeight_sum (hw i) (hne i n)
  let R := fun n (A : Finset I) =>
    splice c (exp (discreteEntropy (Gauss.weight (v n)) (fun a => ∑ i ∈ A, Z n i (a i))))
  have hr (A : Finset I) :
      Tendsto (fun n => R n A) atTop (𝓝 (splice c (exp (subsetEntropy w X A)))) :=
    ((splice_continuous (show 0 < c by linarith)).comp continuous_exp).continuousAt.tendsto.comp
      (cutWeight_discreteEntropy_tendsto hw hs he hmono hcov X A)
  exact le_of_tendsto_of_tendsto'
    (tendsto_finset_sum _ (fun j _ => (hr (block j)).const_mul (lam j))) (hr univ)
    (fun n => finite_splice (Z n) (hv n) (ht n) block lam hlam hpack hc)

end EntropySecondOrder
