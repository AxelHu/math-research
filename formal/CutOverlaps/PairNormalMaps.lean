import CutOverlaps.PairNormalPlanes

/-! Restriction of an ambient quotient to the invariant span L.
The restricted action is encoded on E / ((L ∩ V) + Lᗮ). -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}


theorem linear_mem (l : invariant s L) (n : ℕ) (w : Path A)
    {x : Space K} (hx : x ∈ L) :
    multiply (RatioMark.linear s) n w x ∈ L := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    apply ih (x := (s (w n)).act x)
    rw [RatioMark.act_unitary]
    exact L.smul_mem _ (l _ _ hx)

theorem affine_mem (l : invariant s L) (into : ∀ i, c i ∈ L) (n : ℕ) (w : Path A)
    {x : Space K} (hx : x ∈ L) :
    multiply (Affine.letter (RatioMark.linear s) c) n w x ∈ L := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    apply ih (x := c (w n) + (s (w n)).act x)
    rw [RatioMark.act_unitary]
    exact L.add_mem (into _) (L.smul_mem _ (l _ _ hx))

theorem normal_split (s : A → RatioMark K) (c : A → Space K) (L : Plane K)
    (n : ℕ) (w : Path A) (x : Space K) :
    multiply (Affine.letter (RatioMark.linear s) c) n w x =
      multiply (Affine.letter (RatioMark.linear s) c) n w (L.starProjection x) +
      multiply (RatioMark.linear s) n w (perpendicular L x) := by
  rw [Affine.action,Affine.action,add_assoc,←map_add,add_comm (L.starProjection x),split_plane]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem reduced_order (l : invariant s L) (into : ∀ i, c i ∈ L) (v : invariant s V) (n : ℕ) :
    (productLabel (induced s c V) n).refines
      (productLabel (induced s c ((V ⊓ L) ⊔ Lᗮ)) n) := by
  intro x y h
  rw [quotient_cells_iff v] at h
  rw [quotient_cells_iff (inv_sup (inv_inf v l) (inv_orthogonal l))]
  intro z
  rw [normal_split s c L n y z,normal_split s c L n x z,add_sub_add_comm]
  have hL := L.starProjection_apply_mem z
  have hN := Lᗮ.starProjection_apply_mem z
  refine Submodule.mem_sup.mpr ⟨_,⟨h _,?_⟩,_,?_,rfl⟩
  · exact L.sub_mem (affine_mem l into n y hL) (affine_mem l into n x hL)
  exact Lᗮ.sub_mem (linear_mem (inv_orthogonal l) n y hN)
    (linear_mem (inv_orthogonal l) n x hN)

theorem reduced_rate (l : invariant s L) (into : ∀ i, c i ∈ L) (v : invariant s V) :
    rateOf (induced s c ((V ⊓ L) ⊔ Lᗮ)) p ≤ rateOf (induced s c V) p := by
  refine le_of_tendsto_of_tendsto (rate_limit _ p) (rate_limit _ p) (Eventually.of_forall ?_)
  exact fun n => div_le_div_of_nonneg_right (entropy_refinement p (reduced_order l into v n))
    (Nat.cast_nonneg _)


end CutOverlaps.Dictionary.MetricCode
