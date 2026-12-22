import CutOverlaps.PairNormalQuotient

/-! Identification of the restricted product and all its entropy rates. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}


theorem restricted_eq_on (l : invariant s L) (into : ∀ i, c i ∈ L) (t : invariant s T)
    (n : ℕ) (x y : Path A) :
    multiply (restricted l into T) n y = multiply (restricted l into T) n x ↔
      ∀ z ∈ L, multiply (Affine.letter (RatioMark.linear s) c) n y z -
        multiply (Affine.letter (RatioMark.linear s) c) n x z ∈ T := by
  constructor
  · intro e z hz
    have h := congrFun e ((T.comap L.subtype).mkQ ⟨z,hz⟩)
    rw [restricted_product l into t,restricted_product l into t,restricted_coset] at h
    rwa [←kernel,map_sub,sub_eq_zero]
  intro eq
  funext u
  obtain ⟨z,rfl⟩ := (T.comap L.subtype).mkQ_surjective u
  rw [restricted_product l into t,restricted_product l into t,restricted_coset]
  exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (kills T (eq _ z.property)))

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)


theorem restricted_labels (l : invariant s L) (into : ∀ i, c i ∈ L)
    (t : invariant s T) (sub : T ≤ L) (n : ℕ) :
    productLabel (restricted l into T) n = productLabel (induced s c (T ⊔ Lᗮ)) n := by
  apply Cells.ext
  intro x
  ext y
  rw [product_eq,restricted_eq_on l into t,quotient_cells_iff (inv_sup t (inv_orthogonal l))]
  constructor
  · intro h z
    rw [normal_split s c L n y z,normal_split s c L n x z,add_sub_add_comm]
    have hL := L.starProjection_apply_mem z
    have hN := Lᗮ.starProjection_apply_mem z
    exact Submodule.mem_sup.mpr ⟨_,h _ hL,_,Lᗮ.sub_mem (linear_mem (inv_orthogonal l) n y hN)
      (linear_mem (inv_orthogonal l) n x hN),rfl⟩
  intro h z hz
  rw [←meet_normal sub]
  exact ⟨h z,L.sub_mem (affine_mem l into n y hz) (affine_mem l into n x hz)⟩

theorem restricted_rate (l : invariant s L) (into : ∀ i, c i ∈ L)
    (t : invariant s T) (sub : T ≤ L) :
    rateOf (restricted l into T) p = rateOf (induced s c (T ⊔ Lᗮ)) p := by
  have lim := rate_limit (restricted l into T) p
  simp only [restricted_labels l into t sub] at lim
  exact tendsto_nhds_unique lim (rate_limit _ p)


end CutOverlaps.Dictionary.MetricCode
