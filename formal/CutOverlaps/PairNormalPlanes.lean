import CutOverlaps.PairResidualLeast
import CutOverlaps.PairMetricReport

/-! The interval of planes containing the normal space is isomorphic to
the lattice inside the given invariant span. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}


theorem inv_orthogonal (l : invariant s L) : invariant s Lᗮ := by
  intro i x hx
  have e : perpendicular L x = x :=
    Submodule.starProjection_eq_self_iff.mpr hx
  have h := Lᗮ.starProjection_apply_mem ((s i).unitaryPart x)
  change perpendicular L ((s i).unitaryPart x) ∈ Lᗮ at h
  rwa [rotate_plane _ _ (l i) x,e] at h

theorem meet_normal (t : T ≤ L) : (T ⊔ Lᗮ) ⊓ L = T := by
  rw [sup_inf_assoc_of_le _ t,inf_comm,Submodule.inf_orthogonal_eq_bot,sup_bot_eq]

theorem join_normal (w : Lᗮ ≤ W) : (W ⊓ L) ⊔ Lᗮ = W := by
  rw [sup_comm,inf_comm,←sup_inf_assoc_of_le _ w,sup_comm Lᗮ,
    Submodule.sup_orthogonal_of_hasOrthogonalProjection,top_inf_eq]

theorem rank_normal (t : T ≤ L) :
    (finrank ℝ ↥(T ⊔ Lᗮ) : ℝ) = (finrank ℝ T : ℝ) + finrank ℝ ↥(Lᗮ) := by
  have e : T ⊓ Lᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    rw [← L.inf_orthogonal_eq_bot]
    exact inf_le_inf_right _ t
  have h := Submodule.finrank_sup_add_finrank_inf_eq T Lᗮ
  rw [e,finrank_bot,Nat.add_zero] at h
  exact_mod_cast h

theorem rate_normal_mono [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)
    (l : invariant s L) (v : invariant s V) (w : invariant s W) (le : V ≤ W) (sub : W ≤ L) :
    rateOf (induced s c V) p - rateOf (induced s c (V ⊔ Lᗮ)) p ≤
      rateOf (induced s c W) p - rateOf (induced s c (W ⊔ Lᗮ)) p := by
  have lo : Lᗮ ⊓ W = ⊥ :=
    eq_bot_iff.mpr ((inf_le_inf_left _ sub).trans (by rw [inf_comm,L.inf_orthogonal_eq_bot]))
  have h := submodular_rate (c := c) p (inv_sup v (inv_orthogonal l)) w
  rw [sup_inf_assoc_of_le _ le,lo,sup_bot_eq,sup_right_comm,sup_eq_right.mpr le] at h
  linarith only [h]


end CutOverlaps.Dictionary.MetricCode
