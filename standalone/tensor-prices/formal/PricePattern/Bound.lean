module

public import PricePattern.Table

/-! The finite spectral inequality for a two-letter pattern. -/

@[expose] public section
noncomputable section
namespace PhasePrices

open Real Filter Topology Set

namespace Pattern




variable {k X : Type*} [Field k]

/-- Ordinary spectral point on arrays in one format, restricted
to the three consequences needed for folding sums. -/
structure Fold (N : (X → k) → ℝ) : Prop where
  zero : N 0 = 0
  scalar : ∀ (c : k) f, N (c • f) ≤ N f
  add : ∀ f g, N (f + g) ≤ N f + N g

theorem Fold.sum {N : (X → k) → ℝ} (h : Fold N) {J : Type*}
    (f : J → X → k) (s : Finset J) :
    N (∑ j ∈ s, f j) ≤ ∑ j ∈ s, N (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h.add _ _).trans (add_le_add le_rfl ih)

variable {A E I B ι L : Type*} [Fintype I] [Fintype A] [Fintype E]
  [Fintype ι] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq L]

theorem finite_bound (letter : ι → A × E → L)
    (sep : Function.Injective fun ae i => letter i ae)
    (code : Option (Hist B (Fintype.card I)) ↪ A) (e : E)
    {u v : k} (hne : u ≠ v)
    {N : ((I → B) → k) → ℝ} (h : Fold N)
    {P : ℝ} (proj : ∀ addr, N (slice letter addr (table code u v)) ≤ P)
    (a : B → k) :
    N (fun x => ∏ i, a (x i)) ≤
      2 * (((Fintype.card I : ℝ)+1) ^ Fintype.card B) * P := by
  classical
  let f (s : Hist B (Fintype.card I)) :=
    let c := monomial a s / (v-u)
    c • part letter code e u v (some s) + (-c) • part letter code e u v none
  have eq : (fun x : I → B => ∏ i, a (x i)) = ∑ s, f s := by
    funext x
    rw [Finset.sum_apply]
    exact (synthesis letter sep code e hne a x).symm
  rw [eq]
  refine (h.sum f _).trans ?_
  have le (s : Hist B (Fintype.card I)) : N (f s) ≤ P + P := by
    refine (h.add _ _).trans (add_le_add ?_ ?_)
    · exact (h.scalar _ _).trans (proj _)
    · exact (h.scalar _ _).trans (proj _)
  refine (Finset.sum_le_sum fun s _ => le s).trans ?_
  rw [Finset.sum_const,Finset.card_univ,hist_card,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end Pattern
end PhasePrices
