import CutOverlaps.PairNormalMaps

/-! The restriction to the normal space is an honest product of
orthogonal factors. Modulo the span the scalar factor is the only
discrepancy, so the two entropy rates coincide. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}


def normalRotation (l : invariant s L) (a : A) : Module.End ℝ (↥Lᗮ) :=
  ((s a).unitaryPart.toLinearEquiv.toLinearMap.comp Lᗮ.subtype).codRestrict Lᗮ
    (fun x => inv_orthogonal l a _ x.property)

theorem normalRotation_apply (l : invariant s L) (a : A) (x : ↥Lᗮ) :
    (normalRotation l a x).val = (s a).unitaryPart x := rfl

theorem normal_product (l : invariant s L) (n : ℕ) (w : Path A) (x : ↥Lᗮ) :
    (multiply (Similarity.parts (fun a => (s a).ratio) (normalRotation l)) n w x).val =
      multiply (RatioMark.linear s) n w x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    refine (ih ((s (w n)).ratio • normalRotation l (w n) x)).trans ?_
    change multiply (RatioMark.linear s) n w
      ((s (w n)).ratio • (s (w n)).unitaryPart x.val) =
      multiply (RatioMark.linear s) n w ((s (w n)).act x.val)
    rw [RatioMark.act_unitary]

theorem projected_product (l : invariant s L) (into : ∀ i, c i ∈ L) (n : ℕ)
    (w : Path A) (x : Space K) :
    perpendicular L (multiply (Affine.letter (RatioMark.linear s) c) n w x) =
      multiply (RatioMark.linear s) n w (perpendicular L x) := by
  rw [normal_split s c L,map_add,
    kills L (affine_mem l into n w (L.starProjection_apply_mem x)),zero_add]
  exact Submodule.starProjection_eq_self_iff.mpr
    (linear_mem (inv_orthogonal l) n w (Lᗮ.starProjection_apply_mem x))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem normal_labels (l : invariant s L) (into : ∀ i, c i ∈ L) (n : ℕ) :
    productLabel (induced s c L) n =
      productLabel (Similarity.parts (fun a => (s a).ratio) (normalRotation l)) n := by
  apply Cells.ext
  intro x
  ext y
  rw [product_eq,quotient_eq l,product_eq]
  constructor
  · intro h
    apply AddMonoidHom.ext
    intro z
    apply Subtype.ext
    refine (normal_product l n y z).trans (Eq.trans ?_ (normal_product l n x z).symm)
    have eq := h z.val
    have fix : perpendicular L z.val = z.val :=
      Submodule.starProjection_eq_self_iff.mpr z.property
    rwa [projected_product l into,projected_product l into,fix] at eq
  intro h z
  rw [projected_product l into,projected_product l into]
  let u : ↥Lᗮ := ⟨perpendicular L z,Lᗮ.starProjection_apply_mem z⟩
  exact (normal_product l n y u).symm.trans
    ((congrArg (fun g : AddMonoid.End (↥Lᗮ) => (g u).val) h).trans
      (normal_product l n x u))

theorem normal_rate (l : invariant s L) (into : ∀ i, c i ∈ L) :
    rateOf (induced s c L) p = rateOf (normalRotation l) p := by
  have lim := rate_limit (induced s c L) p
  simp only [normal_labels l into] at lim
  exact (tendsto_nhds_unique lim (rate_limit _ p)).trans
    (Similarity.rate_eq p (fun a => (s a).pos.ne') (normalRotation l))


end CutOverlaps.Dictionary.MetricCode
