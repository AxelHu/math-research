import CutOverlaps.PairNormalLabels
import CutOverlaps.PairNormalAll
import CutOverlaps.PairNormalCompare

/-! Translation of the reduced problem to actual quotient maps on L. -/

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


def reducedScores (l : invariant s L) (into : ∀ i, c i ∈ L) (p : Process A) (T : Plane K) :=
  {y | ∃ W, W ≤ L ∧ T ≤ W ∧ invariant s W ∧
    (finrank ℝ W : ℝ) - (finrank ℝ T : ℝ) + rateOf (restricted l into W) p /
      Natural.chi p s = y}

def onSpan (l : invariant s L) (into : ∀ i, c i ∈ L) (p : Process A) :=
  ∀ T, T ≤ L → invariant s T → IsLeast (reducedScores l into p T) (projected s c p T)

theorem reduced_scores (l : invariant s L) (into : ∀ i, c i ∈ L) (sub : T ≤ L) :
    scores s c p (T ⊔ Lᗮ) = reducedScores l into p T := by
  ext z
  constructor
  · rintro ⟨W,le,w,rfl⟩
    have hi := le_sup_right.trans le
    refine ⟨W ⊓ L,inf_le_right,le_inf (le_sup_left.trans le) sub,inv_inf w l,?_⟩
    have rank := rank_normal (inf_le_right : W ⊓ L ≤ L)
    rw [join_normal hi] at rank
    rw [restricted_rate p l into (inv_inf w l) inf_le_right,join_normal hi,rank,
      rank_normal sub,add_sub_add_right_eq_sub]
  rintro ⟨W,subW,le,w,rfl⟩
  refine ⟨W ⊔ Lᗮ,sup_le_sup le le_rfl,inv_sup w (inv_orthogonal l),?_⟩
  rw [restricted_rate p l into w subW,rank_normal subW,rank_normal sub,
    add_sub_add_right_eq_sub]

theorem Report.onSpan_iff (h : Report s c p) (l : invariant s L) (into : ∀ i, c i ∈ L) :
    onSpan l into p ↔ reduced s c p L := by
  have eq (T : Plane K) (sub : T ≤ L) (t : invariant s T) :
      IsLeast (reducedScores l into p T) (projected s c p T) ↔
        IsLeast (scores s c p (T ⊔ Lᗮ)) (projected s c p (T ⊔ Lᗮ)) := by
    have d := h.projected_reduced l into t
    rw [inf_eq_left.mpr sub] at d
    rw [d,reduced_scores l into sub]
  constructor
  · intro small W hi w
    have h' := (eq _ inf_le_right (inv_inf w l)).mp (small _ inf_le_right (inv_inf w l))
    rwa [join_normal hi] at h'
  intro big T sub t
  exact (eq _ sub t).mpr (big _ le_sup_right (inv_sup t (inv_orthogonal l)))

theorem First.hit (f : First s c p L T) (l : invariant s L) (into : ∀ i, c i ∈ L)
    (small : onSpan l into p) : restrictedScore s c p L T = projected s c p ⊥ := by
  have least := small ⊥ bot_le inv_bot
  have eq (V : Plane K) (sub : V ≤ L) (v : invariant s V) :
      (finrank ℝ V : ℝ) - finrank ℝ ↥(⊥ : Plane K) + rateOf (restricted l into V) p /
        Natural.chi p s = restrictedScore s c p L V := by
    rw [restrictedScore,restricted_rate p l into v sub,finrank_bot,Nat.cast_zero,sub_zero]
  obtain ⟨V,sub,_,v,hit⟩ := least.1
  rw [eq V sub v] at hit
  exact le_antisymm ((f.minimal V sub v).trans_eq hit)
    (least.2 ⟨_,f.contained,bot_le,f.stable,eq T f.contained f.stable⟩)


end CutOverlaps.Dictionary.MetricCode
