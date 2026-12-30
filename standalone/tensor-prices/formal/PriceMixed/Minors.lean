module
public import PriceMixed.Matrix

@[expose] public section

/-!
# The cost estimate on scalar minors

The only matrix hypotheses are disjointness and scalar bijectivity.
The second family of hypotheses consists of the original mixed tests.
-/

namespace PhasePrices.Mixed

noncomputable section
open Finset
open scoped BigOperators

variable {K T L I J : Type*} [Field K] [Fintype T]
  {Y : T → Type*} [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]
  [∀ t, Fintype (Y t)] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Scalar pivots are charged once each. No term proportional to the
length of the ambient phase list appears. -/
theorem nonquadratic_minors {G : (t : T) → L → Y t → ℂ}
    (hg : ∀ t k, Phase (G t k)) {c : ℝ}
    (gap : ∀ k, (∃ t, ¬ Quadratic (G t k)) → c ≤ loss G k)
    (label : J → L) {A : Matrix J I K} (ha : Function.Bijective A.mulVec)
    {R : Finset J} {S S' : Finset I} (hd : Disjoint S S')
    (h : Function.Bijective (minor A R S).mulVec)
    (h' : Function.Bijective (minor A R S').mulVec)
    (bad : ∀ j ∈ R, ∃ t, ¬ Quadratic (G t (label j)))
    (b : (t : T) → J → Y t)
    (f : (t : T) → I → Y t → ℂ) (hf : ∀ t i, Disk (f t i))
    (a : T → ℕ) (l : ℝ)
    (hm : ∀ t, Real.exp (-(2 ^ a t * l)) ≤
      mixed (lifted ha) (b t) (f t) (fun i => G t (label i))) :
    (#R : ℝ) * c ≤ (∑ t, weight (a t)) * l := by
  have hcount := nonquadratic_rows hg gap label (Function.Embedding.subtype (· ∈ R))
    (fun j => bad j.val j.property) (fun _ => lifted ha) b
    (fun _ => increment h) (fun _ => increment h')
    (fun _ => columns_of_minors ha hd h h') f hf a l hm
  simpa only [Fintype.card_coe] using hcount

end
end PhasePrices.Mixed
