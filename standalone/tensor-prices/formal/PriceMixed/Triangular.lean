module
public import PriceMixed.Standard
public import Mathlib.Data.Matrix.Block

@[expose] public section

/-!
# The triangular matrix of the nonquadratic step

The first block may have arbitrary bounded output factors. They enter
the first input factor after splitting the two groups of slots. This
identifies the actual mixed test with the quadratic block expression.
-/

namespace PhasePrices.Mixed

noncomputable section
open Matrix Finset
open scoped BigOperators ComplexConjugate

variable {I J L R K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  [Fintype I] [Fintype J] [Fintype L] [Fintype R]

omit [Fintype L] [Fintype R] in
theorem act_inl (D : Matrix R I K) (P : Matrix L I K) (N : Matrix L J K)
    (x : I ⊕ J → W) (i : R) :
    act (fromBlocks D 0 P N) x (Sum.inl i) = act D (x ∘ Sum.inl) i := by
  simp [act_apply, Fintype.sum_sum_type]

omit [Fintype L] [Fintype R] in
theorem act_inr (D : Matrix R I K) (P : Matrix L I K) (N : Matrix L J K)
    (x : I ⊕ J → W) (i : L) :
    act (fromBlocks D 0 P N) x (Sum.inr i) =
      act P (x ∘ Sum.inl) i + act N (x ∘ Sum.inr) i := by
  simp [act_apply, Fintype.sum_sum_type]

/-- Input factor after grouping the terms in the first block. -/
def leading (D : Matrix R I K) (d : R ⊕ L → W) (f : I ⊕ J → W → ℂ)
    (g : R → W → ℂ) (x : I → W) : ℂ :=
  pack (f ∘ Sum.inl) x * conj (pack g (act D x + d ∘ Sum.inl))

omit [Fintype L] [Fintype J] in
theorem leading_disk (D : Matrix R I K) (d : R ⊕ L → W)
    {f : I ⊕ J → W → ℂ} {g : R → W → ℂ} (hf : ∀ i, Disk (f i)) (hg : ∀ j, Disk (g j)) :
    Disk (leading D d f g) :=
  (pack_disk (fun i => hf (Sum.inl i))).mul
    ((pack_disk hg).comp (fun x => act D x + d ∘ Sum.inl)).conj

variable [DecidableEq I] [DecidableEq J]

theorem triangular_split [Fintype W] {χ : K → ℂ} (hχ : Character χ)
    (D : Matrix R I K) (P : Matrix L I K) (N : Matrix L J K)
    (ha : Function.Bijective (fromBlocks D 0 P N).mulVec)
    (d : R ⊕ L → W) (f : I ⊕ J → W → ℂ) (g : R → W → ℂ) (Q : L → W → K) :
    mixed (lifted ha) d f (Sum.elim g (fun j x => χ (Q j x))) =
      ‖𝔼 z, block P N (fun x => conj (χ x)) Q (d ∘ Sum.inr)
          (leading D d f g) (pack (f ∘ Sum.inr)) z‖ := by
  refine congrArg norm (Fintype.expect_equiv (Equiv.sumArrowEquivProdArrow I J W)
    _ _ fun x => ?_)
  change pack f x * conj (pack _ (act (fromBlocks D 0 P N) x + d)) =
    block _ _ _ _ _ _ _ (x ∘ Sum.inl, x ∘ Sum.inr)
  simp only [block, leading, pack, Fintype.prod_sum_type, output, hχ.sum,
    Function.comp_apply, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, act_inl, act_inr, map_mul]
  ring

variable [DecidableEq L] [Fintype K]
  {T : Type*} [Fintype T] {Y : T → Type*}
  [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)] [∀ t, Fintype (Y t)]

/-- Clearing every detected row of the lower-left block using the
original mixed-test bounds and no auxiliary separation assumption. -/
theorem triangular_charge {χ : K → ℂ} (hχ : Character χ)
    (D : Matrix R I K) (P : Matrix L I K) (N : Matrix L J K)
    (ha : Function.Bijective (fromBlocks D 0 P N).mulVec)
    (hn : Function.Bijective N.mulVec)
    {Q : (t : T) → L → Y t → K}
    {H : (t : T) → L → Y t →ₗ[K] (Y t →ₗ[K] K)}
    (h : ∀ t j, Polar (Q t j) (H t j))
    (d : (t : T) → R ⊕ L → Y t)
    {f : (t : T) → I ⊕ J → Y t → ℂ} {g : (t : T) → R → Y t → ℂ}
    (hf : ∀ t i, Disk (f t i)) (hg : ∀ t i, Disk (g t i)) (a : T → ℕ) (l : ℝ)
    (hm : ∀ t, Real.exp (-(2 ^ a t * l)) ≤
      mixed (lifted ha) (d t) (f t) (Sum.elim (g t) (fun j x => χ (Q t j x))))
    (r s : (t : T) → Y t) (S : Finset L)
    (hs : ∀ j ∈ S, ∃ t, H t j (r t) (s t) ≠ 0) :
    ((P - clear P S).rank : ℝ) * Real.log (Fintype.card K) ≤
      (∑ t, 2 * (2 : ℝ) ^ a t) * l := by
  refine clear_charge hχ.conjugate P N hn h (fun t => d t ∘ Sum.inr)
    (fun t => leading_disk D (d t) (hf t) (hg t))
    (fun t => pack_disk (fun i => hf t (Sum.inr i))) a l ?_ r s S hs
  intro t
  exact (hm t).trans_eq (triangular_split hχ D P N ha (d t) (f t) (g t) (Q t))

end
end PhasePrices.Mixed
