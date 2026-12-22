import CutOverlaps.PairNormalImages

/-! If the normal factor has zero entropy rate, any minimum on the span
lifts to the ambient quotient by adjoining the prescribed kernel. -/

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


def reduced (s : A → RatioMark K) (c : A → Space K) (p : Process A) (L : Plane K) :=
  ∀ W, Lᗮ ≤ W → invariant s W → IsLeast (scores s c p W) (projected s c p W)

theorem lift_rank (above : (V ⊓ L) ⊔ Lᗮ ≤ W) :
    (finrank ℝ ↥(V ⊔ (W ⊓ L)) : ℝ) - finrank ℝ V =
      (finrank ℝ W : ℝ) - finrank ℝ ↥((V ⊓ L) ⊔ Lᗮ) := by
  have le : V ⊓ L ≤ W := le_sup_left.trans above
  have ort : Lᗮ ≤ W := le_sup_right.trans above
  have inter : V ⊓ (W ⊓ L) = V ⊓ L := by
    rw [inf_comm W,←inf_assoc,inf_eq_left.mpr le]
  have e : (finrank ℝ ↥(V ⊔ (W ⊓ L)) : ℝ) + finrank ℝ ↥(V ⊓ (W ⊓ L)) =
      (finrank ℝ V : ℝ) + finrank ℝ ↥(W ⊓ L) := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq V (W ⊓ L)
  have d := rank_normal (inf_le_right : W ⊓ L ≤ L)
  rw [join_normal ort] at d
  rw [inter] at e
  rw [rank_normal inf_le_right]
  linarith only [d,e]

theorem lift_rate (l : invariant s L) (zero : rateOf (induced s c L) p = 0)
    (v : invariant s V) (w : invariant s W) (above : Lᗮ ≤ W) :
    rateOf (induced s c (V ⊔ (W ⊓ L))) p ≤ rateOf (induced s c W) p := by
  have d := rate_normal_mono (c := c) p l (inv_inf w l) l inf_le_right le_rfl
  rw [join_normal above,zero,Submodule.sup_orthogonal_of_hasOrthogonalProjection,
    top_rate,sub_self,sub_nonpos] at d
  exact (antitone_rate p (inv_inf w l) (inv_sup v (inv_inf w l)) le_sup_right).trans d

variable (h : Report s c p) (l : invariant s L) (into : ∀ i, c i ∈ L)

include h l into
theorem Report.ordinary_iff_reduced :
    ordinary s c p ↔ reduced s c p L ∧ rateOf (induced s c L) p = 0 := by
  constructor
  · intro all
    refine ⟨fun W _ => all W,?_⟩
    obtain ⟨W,le,w,eq⟩ := (all L l).1
    rw [h.projected_span l into] at eq
    rcases le.eq_or_lt with rfl|lt
    · rw [sub_self,zero_add,div_eq_zero_iff] at eq
      exact eq.resolve_right h.positive.ne'
    have a := sub_pos.mpr (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt lt) :
      (finrank ℝ L : ℝ) < finrank ℝ W)
    have b := div_nonneg ((h.top.ge).trans (antitone_rate p w inv_top le_top)) h.positive.le
    exact False.elim ((add_pos_of_pos_of_nonneg a b).ne' eq)
  rintro ⟨small,zero⟩ V v
  have t := inv_sup (inv_inf v l) (inv_orthogonal l)
  obtain ⟨W,above,w,eq⟩ := (small _ le_sup_right t).1
  rw [h.projected_reduced l into v] at eq
  have upper := div_le_div_of_nonneg_right
    (lift_rate l zero v w (le_sup_right.trans above)) h.positive.le
  have valid := inv_sup v (inv_inf w l)
  refine ⟨⟨_,le_sup_left,valid,le_antisymm ?_ (h.bounds V v ⟨_,le_sup_left,valid,rfl⟩)⟩,
    h.bounds V v⟩
  rw [lift_rank above]
  exact (add_le_add le_rfl upper).trans_eq eq


end CutOverlaps.Dictionary.MetricCode
