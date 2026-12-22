import CutOverlaps.PairNormalPlanes

/-! The least ordinary minimizing kernel on the span, written in
the original ambient space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A}


def restrictedScore (s : A → RatioMark K) (c : A → Space K) (p : Process A)
    (L T : Plane K) :=
  (finrank ℝ T : ℝ) + rateOf (induced s c (T ⊔ Lᗮ)) p / Natural.chi p s

structure First (s : A → RatioMark K) (c : A → Space K) (p : Process A)
    (L T : Plane K) : Prop where
  contained : T ≤ L
  stable : invariant s T
  minimal : ∀ V, V ≤ L → invariant s V → restrictedScore s c p L T ≤ restrictedScore s c p L V
  least : ∀ V, V ≤ L → invariant s V → restrictedScore s c p L T = restrictedScore s c p L V →
    T ≤ V

theorem restricted_eq (t : T ≤ L) :
    restrictedScore s c p L T = objective s c p Lᗮ (T ⊔ Lᗮ) := by
  rw [restrictedScore,objective,rank_normal t,add_sub_cancel_right]

theorem first (l : invariant s L) (positive : 0 < Natural.chi p s) :
    ∃ T, First s c p L T := by
  obtain ⟨H,w,h,best,below⟩ := least_score (c := c) p positive Lᗮ
  refine ⟨H ⊓ L,inf_le_right,inv_inf h l,?_,?_⟩
  · intro V sub v
    rw [restricted_eq inf_le_right,join_normal w,restricted_eq sub]
    exact best.2 ⟨_,le_sup_right,inv_sup v (inv_orthogonal l),rfl⟩
  intro V sub v e
  rw [restricted_eq inf_le_right,join_normal w,restricted_eq sub] at e
  have cmp := below _ le_sup_right (inv_sup v (inv_orthogonal l)) e.symm
  exact (inf_le_inf_right L cmp).trans_eq (meet_normal sub)


end CutOverlaps.Dictionary.MetricCode
