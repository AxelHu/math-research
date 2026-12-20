import ConditionalPowers.OriginalReturnSimultaneous

/-! Geometry of a joint grid fibre. This section isolates the genuine
uniform plane-cover input in the upper estimate of Resonant clocks §7. -/

noncomputable section
open Set Real Metric
open scoped Classical
namespace ConditionalPowers.OriginalReturnProducts.Sources
open OriginalSourceFamilies OriginalReturnClass OriginalReturnInformation

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Sources F}

def Test.plane (P : S.Test) : Submodule ℝ F :=
  (Submodule.pi univ P.V).map S.e.toLinearEquiv.toLinearMap

def Test.rank (P : S.Test) (O : Set F) (G : F → Y) : ℕ :=
  sSup ((fun x => Module.finrank ℝ (P.plane.map (fderiv ℝ G x).toLinearMap)) '' O)

/-- The sole tame covering premise. Its centres and the number of
balls may depend on the affine translate, but the additive constant
in the exponent is uniform on a compact restriction. -/
def PlaneCover (S : Sources F) (O : Set F) (G : F → Y) : Prop :=
  ∀ K : Set F, IsCompact K → K ⊆ O → ∃ M : ℝ, ∀ P : S.Test, ∀ y : F,
    ∀ t : ℝ, 1 < t → ∃ n : ℕ, ∃ z : Fin n → Y,
      (n : ℝ) ≤ exp (t*P.rank O G+M) ∧
        ∀ w ∈ K, w-y ∈ P.plane → ∃ j, dist (G w) (z j) ≤ exp (-t)

namespace Axes
variable (A : S.Axes)

def reading (t : ℝ) (P : S.Test) (x : S.Product) :=
  fun i => grid (A.Q i (P.V i)) (A.R i) t (x i)

def scale := ‖S.e.toContinuousLinearMap‖ * ∑ i, 2 * A.D i

theorem scale_nonneg : 0 ≤ A.scale := by
  unfold scale D
  positivity

theorem translate {t : ℝ} {P : S.Test} {x y : S.Product}
    (hx : ∀ i, x i ∈ carrier (S.arm i)) (hy : ∀ i, y i ∈ carrier (S.arm i))
    (eq : A.reading t P x = A.reading t P y) :
    ∃ z, z-S.e y ∈ P.plane ∧ dist (S.e x) z ≤ A.scale * exp (-t) := by
  have h (i : S.I) : Tube (P.V i) (x i) (y i) (2*A.D i*exp (-t)) :=
    grid_lift (A.bounds i (P.V i)) (observed_bound (A.bounds i _) (hx i))
      (observed_bound (A.bounds i _) (hy i)) (congrFun eq i)
  choose v hv e using h
  refine ⟨S.e (y+v),?_,?_⟩
  · rw [map_add,add_sub_cancel_left]
    exact ⟨v,fun i _ => hv i,rfl⟩
  · rw [dist_eq_norm,←map_sub,scale,mul_assoc]
    apply (S.e.toContinuousLinearMap.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have pos (i : S.I) : 0 ≤ 2*A.D i := mul_nonneg (by norm_num) (A.bounds i (P.V i)).nonneg
    apply (pi_norm_le_iff_of_nonneg
      (mul_nonneg (Finset.sum_nonneg fun i _ => pos i) (exp_pos (-t)).le)).mpr
    intro i
    change ‖x i-(y i+v i)‖ ≤ _
    rw [← sub_sub]
    exact (e i).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ => pos j) (Finset.mem_univ i)) (exp_pos _).le)

end Axes
end ConditionalPowers.OriginalReturnProducts.Sources
