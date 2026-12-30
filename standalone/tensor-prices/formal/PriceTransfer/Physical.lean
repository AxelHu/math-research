module
public import PriceTransfer.Comparison

@[expose] public section

/-!
# Two coordinate systems on one finite abelian group

Splitting each side into its levels gives the full frequency bijection.
The original physical factors are unrestricted complex functions and
the local Hellinger inputs use their actual Fourier coefficients.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

open scoped BigOperators

variable {X : Type*} [AddCommGroup X] [Fintype X]
    {ι : Type*} [LinearOrder ι] [Fintype ι]
    {A B G : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Fintype (A i)]
    [∀ i, AddCommGroup (B i)] [∀ i, Fintype (B i)]
    [∀ i, AddCommGroup (G i)]

def pull (x : X ≃+ (∀ i, A i)) (i : ι) (χ : Dual (A i)) : Dual X :=
  χ.compAddMonoidHom ((Pi.evalAddMonoidHom A i).comp x.toAddMonoidHom)

omit [Fintype X] [∀ i, Fintype (A i)] in
private lemma isolate (x : X ≃+ (∀ i, A i)) (α : ∀ i, Dual (A i)) (j : ι) (v : A j) :
    (∑ i, pull x i (α i)) (x.symm (Pi.single j v)) = α j v := by
  rw [AddChar.sum_apply, prod_eq_single_of_mem j (mem_univ _)]
  · change α j (x (x.symm _) j) = _
    rw [x.apply_symm_apply, Pi.single_eq_same]
  intro i _ hi
  change α i (x (x.symm _) i) = _
  rw [x.apply_symm_apply, Pi.single_eq_of_ne hi, AddChar.map_zero_eq_one]

theorem pull_bijective (x : X ≃+ (∀ i, A i)) :
    Function.Bijective (fun α : ∀ i, Dual (A i) => ∑ i, pull x i (α i)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro α β he
    funext i
    apply AddChar.ext
    intro v
    exact (isolate x α i v).symm.trans
      ((congrArg (fun χ : Dual X => χ (x.symm (Pi.single i v))) he).trans (isolate x β i v))
  · simp only [Dual, Fintype.card_pi, AddChar.card_eq]
    rw [Fintype.card_congr x.toEquiv, Fintype.card_pi]

def coordinates (x : X ≃+ (∀ i, A i)) : (∀ i, Dual (A i)) ≃ Dual X :=
  Equiv.ofBijective _ (pull_bijective x)

def coupling (x : X ≃+ (∀ i, A i)) (y : X ≃+ (∀ i, B i)) :
    (∀ i, Dual (A i)) ≃ (∀ i, Dual (B i)) :=
  ((coordinates x).trans (Equiv.neg _)).trans (coordinates y).symm

theorem matched_coordinates (x : X ≃+ (∀ i, A i)) (y : X ≃+ (∀ i, B i)) :
    Matched (pull x) (pull y) (coupling x y) := by
  intro α β
  rw [sum_add_distrib]
  change coordinates x α + coordinates y β = 0 ↔
    (coordinates y).symm (-(coordinates x α)) = β
  rw [Equiv.symm_apply_eq]
  exact add_eq_zero_iff_neg_eq

omit [Fintype X] [LinearOrder ι] [Fintype ι] in
lemma expansion (x : X ≃+ (∀ i, A i)) (a : ∀ i, A i → ℂ) (i : ι) (t : X) :
    factor (pull x) (fun j => fourier (a j)) i t = a i (x t i) :=
  inversion _ _

/-- The comparison in physical coordinates, with no frequency
matching or character expansion supplied as a hypothesis. -/
theorem physical [∀ i, Fintype (G i)] [∀ i, DecidableEq (G i)]
    (x : X ≃+ (∀ i, A i)) (y : X ≃+ (∀ i, B i))
    (P : Projections (pull x) (pull y) G)
    (a : ∀ i, A i → ℂ) (b : ∀ i, B i → ℂ) (d : ∀ i, G i → ℝ) (C L : ι → ℝ)
    (hc : ∀ i, 0 ≤ C i) (hl : ∀ i, 0 ≤ L i)
    (h : ∀ i v, Real.exp (d i v) *
      affinity (P.p i) (P.q i) (fun t => ‖fourier (a i) t‖)
        (fun t => ‖fourier (b i) t‖) v ≤ C i)
    (hs : SliceBound (fun i t => a i (x t i) * b i (y t i)) (P.profile d) L) :
    ‖𝔼 t, ∏ i, a i (x t i) * b i (y t i)‖ ≤ √(∏ i, L i) * √(∏ i, C i) := by
  have he : factor (joint (pull x) (pull y))
      (jointCoeff (fun i => fourier (a i)) (fun i => fourier (b i))) =
      fun i t => a i (x t i) * b i (y t i) := by
    funext i t
    rw [joint_factor, expansion, expansion]
  rw [← he] at hs
  simpa only [expansion] using P.compare (matched_coordinates x y)
    (fun i => fourier (a i)) (fun i => fourier (b i)) d C L hc hl h hs

end
end PhasePrices.Transfer
