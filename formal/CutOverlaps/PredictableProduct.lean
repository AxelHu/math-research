import CutOverlaps.PredictablePricing

noncomputable section

/-! Restrict the independence argument to pairs
lying in the same rectangular history cell. Outside
that event their product mass vanishes. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Predict
open Narrow

variable {E : Type*} {m : ℕ} (p : Fin m → Law E) {C : Set (Samples p)}

theorem factor_on (ok : rectangle p C) (i : Fin m)
    (U V : Samples p → ℝ)
    (moves : ∀ x ∈ C, ∀ y ∈ C, U (replace p i x y) = U y)
    (fixed : ∀ x ∈ C, ∀ y ∈ C, V (replace p i x y) = V x) :
    apart (Narrow.copies p) C U V := by
  intro f g
  have one : (Narrow.copies p).real C = ∫ _ in C, (1:ℝ) ∂Narrow.copies p := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [one,double,double]
  refine Fintype.sum_equiv (exchange p i) _ _ ?_
  rintro ⟨x,y⟩
  change _ = weight _ _ (replace p i x y) * weight _ _ (replace p i y x) *
    (f (U (replace p i x y)) * g (V (replace p i y x)))
  rw [internal p ok,two,one_mul]
  split
  · rename_i h
    rw [moves _ h.1 _ h.2,fixed _ h.2 _ h.1]
  rw [zero_mul,zero_mul]

def localRead (C : Set (Samples p)) (F : Fin m → Samples p → ℝ) :=
  ∀ i, ∀ x ∈ C, ∀ y ∈ C, x i = y i → F i x = F i y

theorem product_free (ok : rectangle p C) (F : Fin m → Samples p → ℝ)
    (reads : localRead p C F) : free (Narrow.copies p) C F := by
  intro i S out
  apply factor_on p ok i
  · exact fun x hx y hy => reads i _ (ok i _ hx _ hy) _ hy (by simp [replace])
  intro x hx y hy
  exact sum_congr rfl fun j hj =>
    reads j _ (ok i _ hx _ hy) _ hx (by simp [replace,show j ≠ i by rintro rfl; exact out hj])

end CutOverlaps.Dictionary.Predict

/-! The reference on spelling indices has full
support and the relative information at each point is
the difference between product and joint surprises. -/

open MeasureTheory Real
namespace CutOverlaps.Dictionary.Predict
open Narrow

variable {E : Type*} {m : ℕ} (p : Fin m → Law E) (P : Measure (Samples p))

theorem support : covers P (Narrow.copies p) := by
  intro x _
  rw [Narrow.atom]
  exact Finset.prod_pos fun i _ => (p i).positive _

theorem information (x : Samples p) :
    log (P.real {x}) - log ((Narrow.copies p).real {x}) =
      log 2 * ((∑ i, bits ((p i).weight (x i))) - bits (P.real {x})) := by
  rw [Narrow.atom,Real.log_prod (fun i _ => ((p i).positive (x i)).ne')]
  unfold bits
  rw [←Finset.sum_div,Finset.sum_neg_distrib]
  have h := log_two_pos
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem raw : price μ id = ∫ x, bits (μ.real {x}) ∂μ := by
  rw [price,Cells.entropy,setIntegral_univ]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    simp only [Cells.score,Cells.pointCost,Cells.pair,Cells.blank_at,Set.univ_inter,
      probReal_univ,show bits 1 = 0 by simp [bits],sub_zero]
    rfl

end CutOverlaps.Dictionary.Predict

/-! With the given one-coordinate marginals the
penalty is exactly the entropy excess of the separate
spellings over their joint law. -/

open MeasureTheory Real
namespace CutOverlaps.Dictionary.Predict
open Narrow

variable {E : Type*} {m : ℕ} (p : Fin m → Law E) (P : Measure (Samples p))
    [IsProbabilityMeasure P]

def marginals := ∀ i, P.map (fun x => x i) = (p i).mass

theorem one_coordinate (law : marginals p P) (i : Fin m) :
    (∫ x, bits ((p i).weight (x i)) ∂P) = price (p i).mass id := by
  let f (j : Fin (p i).size) := bits ((p i).weight j)
  have push : (∫ j, f j ∂P.map (fun x => x i)) = ∫ x, f (x i) ∂P :=
    integral_map (measurable_pi_apply i).aemeasurable
      (Integrable.of_finite (f := f)).aestronglyMeasurable
  rw [law i] at push
  rw [raw]
  exact push.symm

theorem excess (law : marginals p P) :
    cost P (Narrow.copies p) =
      log 2 * ((∑ i, price (p i).mass id) - price P id) := by
  unfold cost
  simp_rw [information]
  rw [integral_const_mul,integral_sub Integrable.of_finite Integrable.of_finite,
    integral_finset_sum _ (fun _ _ => Integrable.of_finite),raw P]
  simp_rw [one_coordinate p P law]

end CutOverlaps.Dictionary.Predict

/-! A usable product criterion. Each decision and
the previous bill are observable in the history.
For a selected row its entries may depend on the
whole history and their own individual spellings. -/

open MeasureTheory Real
open scoped Classical
namespace CutOverlaps.Dictionary.Predict
open Narrow

variable {E : Type*} {m : ℕ} (p : Fin m → Law E)
    (F : ℕ → Fin m → Samples p → ℝ) (G : ℕ → Set (Samples p))
    (D η : ℝ) (n : ℕ)

structure Boxes where
  past : ℕ → Cells (Samples p)
  range : ∀ k < n, ∀ i x, 0 ≤ F k i x ∧ F k i x ≤ D
  fixed : ∀ k < n, ∀ x, ∀ y ∈ (past k).atPoint x, y ∈ G k ↔ x ∈ G k
  visible : ∀ k < n, ∀ x, ∀ y ∈ (past k).atPoint x, carry F G k y = carry F G k x
  shape : ∀ k < n, ∀ x ∈ G k, rectangle p ((past k).atPoint x)
  localRead : ∀ k < n, ∀ x ∈ G k, Predict.localRead p ((past k).atPoint x) (F k)
  low : ∀ k < n, ∀ x ∈ G k, ∑ i, mean (Narrow.copies p) ((past k).atPoint x) (F k i) ≤ η

namespace Boxes

variable {p F G D η n} (r : Boxes p F G D η n)

def rows : Rows F G (Narrow.copies p) D η n where
  past := r.past
  range := r.range
  fixed := r.fixed
  visible := r.visible
  split k hk x hx := product_free p (r.shape k hk x hx) _ (r.localRead k hk x hx)
  low := r.low

include r in
theorem bound (hd : 0 < D) (hn : 0 ≤ η)
    {P : Measure (Samples p)} [IsProbabilityMeasure P] (law : marginals p P) :
    (∫ y, carry F G n y ∂P) ≤ (exp 1 - 1)*(n:ℝ)*η +
      D * (log 2 * ((∑ i, price (p i).mass id) - price P id)) := by
  rw [←excess p P law]
  exact r.rows.transfer hd hn (support p P)

end Boxes
end CutOverlaps.Dictionary.Predict
