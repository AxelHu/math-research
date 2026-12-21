import CutOverlaps.FactorEntropy

/-! Strict positivity on realized observations and the
Kraft bound on any possible list of distinct outputs. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Affine

variable {A E : Type*} [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [AddCommMonoid E] (p : Process A)
    (f : A → AddMonoid.End E) (b t : ℕ)

theorem code_positive (hp : p.Positive) (w : Word A (t*b)) :
    0 < code p f b t (factors f b t w) := by
  refine (show 0 < wordProb p w from p.cylinder_pos hp w).trans_le
    (measureReal_mono ?_)
  intro x hx
  exact congrArg (factors f b t) hx

theorem kraft {J : Type*} [Fintype J] (label : J → Fin t → AddMonoid.End E)
    (inj : Function.Injective label) :
    ∑ j, code p f b t (label j) ≤ 1 := by
  let S (j : J) := {x | factors f b t (block 0 (t*b) x) = label j}
  have meas (j) : MeasurableSet (S j) :=
    prefix_measurable (fun w => factors f b t w = label j)
  have dis : PairwiseDisjoint (↑(Finset.univ : Finset J) : Set J) S := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ hi hj => ne (inj (Eq.trans (Eq.symm hi) hj))
  change (∑ j, p.law.real (S j)) ≤ _
  rw [←measureReal_biUnion_finset dis (fun j _ => meas j)]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem code_supported (hp : p.Positive) {k : ℕ} (w : Fin k → Word A (t*b))
    (u : Split.Tags (fun j => factors f b t (w j))) : 0 < code p f b t u.val := by
  let σ := fun j => factors f b t (w j)
  obtain ⟨j,hj⟩ := Split.represented σ u
  have eq : factors f b t (w j) = u.val := congrArg Subtype.val ((Split.mem σ u j).mp hj)
  rw [←eq]
  exact code_positive p f b t hp (w j)

end CutOverlaps.Dictionary.Affine
