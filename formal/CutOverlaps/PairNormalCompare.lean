import CutOverlaps.PairNormalImages
import CutOverlaps.PairNormalFirst

/-! A whole-space minimizer attaining the dimension lies inside the span.
The normal part can then carry no additional entropy over that minimizer. -/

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

variable (h : Report s c p) (l : invariant s L) (into : ∀ i, c i ∈ L)

include h l into


theorem Report.restricted_bound (v : invariant s V) (sub : V ≤ L) :
    projected s c p ⊥ ≤ restrictedScore s c p L V := by
  rw [← h.projected_normal l into,restricted_eq sub]
  exact h.bounds _ (inv_orthogonal l) ⟨_,le_sup_right,inv_sup v (inv_orthogonal l),rfl⟩

theorem Report.attainment (v : invariant s V)
    (eq : (finrank ℝ V : ℝ) + rateOf (induced s c V) p / Natural.chi p s =
      projected s c p ⊥) :
    V ≤ L ∧ restrictedScore s c p L V = projected s c p ⊥ ∧
      rateOf (induced s c V) p = rateOf (induced s c (V ⊔ Lᗮ)) p := by
  have hi := h.restricted_bound l into (inv_inf v l) inf_le_right
  have lo := div_le_div_of_nonneg_right (reduced_rate p l into v) h.positive.le
  have sub : V ≤ L := by
    have lt : (finrank ℝ V : ℝ) ≤ finrank ℝ ↥(V ⊓ L) := by
      unfold restrictedScore at hi
      linarith only [eq,hi,lo]
    have e : V ⊓ L = V := Submodule.eq_of_le_of_finrank_le inf_le_left (Nat.cast_le.mp lt)
    exact inf_eq_left.mp e
  rw [inf_eq_left.mpr sub] at hi lo
  have same : rateOf (induced s c V) p = rateOf (induced s c (V ⊔ Lᗮ)) p := by
    apply (div_left_inj' h.positive.ne').mp
    unfold restrictedScore at hi
    linarith only [eq,hi,lo]
  exact ⟨sub,by rw [restrictedScore,←same,eq],same⟩

theorem Report.ambient_iff (first : First s c p L T) :
    IsLeast (scores s c p ⊥) (projected s c p ⊥) ↔
      restrictedScore s c p L T = projected s c p ⊥ ∧
      rateOf (induced s c T) p = rateOf (induced s c (T ⊔ Lᗮ)) p := by
  constructor
  · rintro ⟨⟨V,_,v,eq⟩,_⟩
    rw [finrank_bot,Nat.cast_zero,sub_zero] at eq
    obtain ⟨sub,hit,same⟩ := h.attainment l into v eq
    have best := le_antisymm ((first.minimal V sub v).trans_eq hit)
      (h.restricted_bound l into first.stable first.contained)
    have le := first.least V sub v (best.trans hit.symm)
    have bound := rate_normal_mono (c := c) p l first.stable v le sub
    rw [same,sub_self,sub_nonpos] at bound
    exact ⟨best,le_antisymm bound (antitone_rate p first.stable
      (inv_sup first.stable (inv_orthogonal l)) le_sup_left)⟩
  rintro ⟨hit,same⟩
  refine ⟨⟨T,bot_le,first.stable,?_⟩,h.bounds ⊥ inv_bot⟩
  rw [finrank_bot,Nat.cast_zero,sub_zero,same]
  exact hit


end CutOverlaps.Dictionary.MetricCode
