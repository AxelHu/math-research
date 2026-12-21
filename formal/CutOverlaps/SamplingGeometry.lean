import CutOverlaps.ProductChart

/-! The geometric input consists of the reference law, good
continuations and tests on full report cells. These choices
precede the rejected-word and density cutoffs. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Grid Phase

universe uX
variable {X : Type uX} {A I ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Fintype I] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} {ε η t β θ : ℝ}
    {b a N D M h : ℕ} {e : Ends p ν ε η} {s : Presentation f I}
    {F V : Cells (Path A)}

structure Sample (p : Process A) (s : Presentation f I) (θ : ℝ)
    (ν : ι → Measure (Future A)) (b N a D : ℕ) (β : ℝ) where
  j : ι
  m : ℕ
  n : ℕ
  short : m ≤ n
  len : b+n ≤ D*N
  good : Set (Word A m)
  bad : (experiment p b (ν j)).real (block b m ⁻¹' good)ᶜ ≤ 1/4
  observe : ∀ F : Cells (Path A), (words A b).refines F →
    Accurate f b F (period (2*(D*N))) → ∀ M : ℕ,
    ∃ mark, ∃ hm : MeasurableSet mark, ∀ z : Path A, block b m z ∈ good →
      Nonempty (ProductTests f (experiment p b (ν j))
        ((words A b).pair (continuation A b m))
        (((continuation A b n).pair (s.coding.cell θ M)).pair (Cells.flag mark hm))
        ((F.pair (continuation A b m)).atPoint z) b N a D M β)

structure Setup (e : Ends p ν ε η) (b N : ℕ) (β : ℝ) : Prop where
  pos : 0 < β
  le : β ≤ 1
  small : ε ≤ β/16
  budget : η ≤ 1/8
  size : b ≤ N
  nonzero : 1 ≤ N

namespace Sample

variable (u : Sample p s θ ν b N a D β)

def choose (d : Setup e b N β) : Selection e u.j b N β where
  m := u.m
  G := block b u.m ⁻¹' u.good
  good := by
    have eq : block b u.m ⁻¹' u.good =
        ⋃ w ∈ u.good, {x : Path A | block b u.m x = w} := by
      ext x
      simp
    rw [eq]
    exact MeasurableSet.biUnion (countable_univ.mono (subset_univ _))
      (fun w _ => cylinder_measurable _ _)
  fixed := by
    intro x hx y hy
    change block b u.m y ∈ u.good
    rw [show block b u.m y = block b u.m x from hy]
    exact hx
  bad := u.bad
  pos := d.pos
  cap := d.le
  accuracy := d.small
  small := d.budget
  size := d.size
  nonzero := d.nonzero

variable [Nonempty A]

theorem offers (d : Setup e b N β) (w : Window A a N D M h t)
    (word : (words A b).refines F)
    (accurate : Accurate f b F (period (2*(D*N)))) (apart : Apart f b V (tolerance t)) :
    ∃ mark, ∃ hm : MeasurableSet mark, Charts.{uX,_,_} (u.choose d) F V
      (((continuation A b u.n).pair (s.coding.cell θ M)).pair (Cells.flag mark hm)) := by
  obtain ⟨mark,hm,tests⟩ := u.observe F word accurate M
  exact ⟨mark,hm,charts (l := u.choose d) w accurate apart tests⟩

end Sample
end CutOverlaps.Geometric
