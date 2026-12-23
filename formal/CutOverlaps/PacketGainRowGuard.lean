import CutOverlaps.PacketGainRowDiameter

/-! Construct a guarded pressure row on the original stationary path.
The only observation inequality supplied by the test is a lower
bound on the information it obtains about the original packet records. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Line

variable {K : Set unitInterval} (q : Source K)

namespace Source
open CollisionSum (wordLaw guardWitness Row)

variable {G : Type} {X : Type*} {V : Type} [Fintype G] [Fintype X] [MetricSpace X]
    (g : q.A → G) (u : q.A → X) {k l r : ℕ} {R x ζ ε C b : ℝ} {p : X → ℝ}

def prior (a : G) := q.ν.real (g ⁻¹' {a})

theorem prior_total : ∑ a, q.prior g a = 1 := by
  have dis : Set.PairwiseDisjoint (↑(Finset.univ : Finset G) : Set G)
      (fun a => g ⁻¹' {a}) := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun _ hi hj => ne
      ((show g _ = i from hi).symm.trans (show g _ = j from hj))
  have full : (⋃ a ∈ (Finset.univ : Finset G), g ⁻¹' {a}) = univ := by
    ext z
    simp
  unfold prior
  rw [← measureReal_biUnion_finset dis (fun _ _ => (Set.toFinite _).measurableSet),
    full,probReal_univ]

theorem guard_total (k : ℕ) :
    ∑ a, wordLaw (q.prior g) k a = 1 :=
  CollisionSum.wordLaw_total (q.prior_total g) k

def actual (z : Row G k → Row X k → V) :=
  readTable g u (k := k) (fun a => z a.1 a.2)

theorem guard_row (law : Factors q.ν g u (q.prior g) p)
    (hp : ∀ a, 0 < p a) (pos : 0 < R) (card : (Fintype.card X:ℝ) ≤ R)
    (sensitive : q.Sensitive g u) (inv : q.Inverse r) (per : (r:ℝ) ≤ x^2)
    (small : ζ < 1/20) (fits : 2 ≤ x ∧ 4 ≤ ζ*x ∧ x^5 ≤ (depth ((1-ζ)*x):ℝ))
    (width : x^2 ≤ k) (length : ((k+l:ℕ):ℝ) ≤ (1+ε/10)*k)
    (many : ((k+l:ℕ):ℝ) ≤ x^3)
    (z : Row G k → Row X k → V)
    (witness : ∀ a d : Row X k, (∀ i, Scale.part R x (d i) = Scale.part R x (a i)) →
      guardWitness (wordLaw (q.prior g) k) z (Scale.part R (2*x)) b a d)
    (test : (1-ε/10) * entropy q.paths univ (q.actual g u z) (q.coarseRow g u k R x) ≤
      q.rowInfo k l (q.coarseRow g u k R x) ((2+5*ζ)*x) + C) :
    Nonempty (Scale.RowTest p q.track R b ε ζ (C+4*three) x) := by
  have bound := q.row_bound (q.coarse_known g u k R x)
    (q.coarse_diameter g u sensitive k pos card x) inv per many small fits
  refine ⟨⟨k,l,width,length,Row G k,V,wordLaw (q.prior g) k,?_,q.guard_total g k,z,witness,
    (k+l:ℕ) * Scale.span q.track ζ x,?_,le_rfl⟩⟩
  · exact fun _ => Finset.prod_nonneg (fun _ _ => measureReal_nonneg)
  · rw [← table_entropy q.ν g u law hp (fun a i => Scale.part R x (a i)) z]
    refine test.trans ((add_le_add bound le_rfl).trans_eq ?_)
    ring

end Source
end DistinctPressure.PacketGain
