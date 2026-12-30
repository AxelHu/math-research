module
public import PriceMixed.Rectangle
public import PriceMixed.Minors
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.Normed.Ring.Finite

@[expose] public section

/-!
# Standard additive characters and integral bounds for scalar matrices
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset Matrix
open scoped BigOperators

theorem standard_character (p : ℕ) [Fact p.Prime] :
    Character (ZMod.stdAddChar (N := p)) := by
  let χ := ZMod.stdAddChar (N := p)
  refine ⟨χ.norm_apply, χ.map_add_eq_mul, 1, ?_⟩
  intro he
  exact one_ne_zero (ZMod.injective_stdAddChar (he.trans χ.map_zero_eq_one.symm))

variable {I J K L T : Type*} [Field K] [Fintype I] [Fintype J] [Fintype T]
  [DecidableEq I] [DecidableEq J] {W : T → Type*} [∀ t, AddCommGroup (W t)]
  [∀ t, Module K (W t)] [∀ t, Fintype (W t)]

/-- A length-independent integral bound usable for every double
minor supported on the prescribed set of bad rows. The scalar
bijectivity assumptions are exactly the conclusions of the minor
result in the separate matrix package. -/
theorem pivot_bound {G : (t : T) → L → W t → ℂ}
    (hg : ∀ t k, Phase (G t k)) {c : ℝ} (hc : 0 < c)
    (gap : ∀ k, (∃ t, ¬ Quadratic (G t k)) → c ≤ loss G k)
    (label : J → L) {A : Matrix J I K} (ha : Function.Bijective A.mulVec)
    (badRows : Finset J) (bad : ∀ j ∈ badRows, ∃ t, ¬ Quadratic (G t (label j)))
    (b : (t : T) → J → W t)
    (f : (t : T) → I → W t → ℂ) (hf : ∀ t i, Disk (f t i))
    (a : T → ℕ) (l : ℝ)
    (hm : ∀ t, Real.exp (-(2 ^ a t * l)) ≤
      mixed (lifted ha) (b t) (f t) (fun i => G t (label i))) :
    ∀ R ⊆ badRows, ∀ S S' : Finset I, Disjoint S S' →
      Function.Bijective (minor A R S).mulVec →
      Function.Bijective (minor A R S').mulVec →
      #R ≤ ⌊(∑ t, weight (a t)) * l / c⌋₊ := by
  intro R hr S S' hd h h'
  exact Nat.le_floor ((le_div_iff₀ hc).mpr
    (nonquadratic_minors hg gap label ha hd h h' (fun j hj => bad j (hr hj)) b f hf a l hm))

/-- Integral bound simultaneously on all disjoint rectangles of one
tested scalar matrix. -/
theorem rectangle_bound [Fintype K] {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
    {χ : K → ℂ} (hχ : Character χ)
    {A : Matrix J I K} (ha : Function.Bijective A.mulVec)
    {Q : J → V → K} {H : J → V →ₗ[K] (V →ₗ[K] K)} (h : ∀ j, Polar (Q j) (H j))
    (d : J → V) {f : I → V → ℂ} (hf : ∀ i, Disk (f i))
    {a : ℕ} {l : ℝ} (hm : Real.exp (-(2 ^ a * l)) ≤
      mixed (lifted ha) d f (fun j x => χ (Q j x)))
    (r t : V) :
    ∀ R S : Finset I, Disjoint R S →
      (minor (tested A H r t) R S).rank ≤ ⌊2 * (2 : ℝ) ^ a * l / Real.log (Fintype.card K)⌋₊ := by
  intro R S hd
  have hp : 0 < Real.log (Fintype.card K) := Real.log_pos (by exact_mod_cast Fintype.one_lt_card)
  exact Nat.le_floor ((le_div_iff₀ hp).mpr (rectangle_charge hχ ha h d hf hm r t hd))

end
end PhasePrices.Mixed
