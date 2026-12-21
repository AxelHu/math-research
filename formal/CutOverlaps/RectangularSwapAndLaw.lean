import CutOverlaps.ReferenceVariance

noncomputable section

/-! One row of a product history. By swapping the
selected coordinate with an independent copy one
can read its conditional law using just its own label.
No product density formula for a posterior is needed. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Rectangle
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (A B : Set Ω)

theorem mixed (f g : Ω → ℝ) :
    (∫ x in A, f x ∂μ)*(∫ y in B, g y ∂μ) =
      ∑ z : Ω × Ω, weight μ A z.1 * weight μ B z.2 * (f z.1 * g z.2) := by
  rw [Odds.sum_rule,Odds.sum_rule,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

variable {E L : Type*} {m : ℕ} (p : Fin m → Law E) (a : Fin m → E → L)

def value (i : Fin m) (x : Samples p) := (p i).value (x i)

def slab (i : Fin m) (x : Samples p) := {y | a i (value p i y) = a i (value p i x)}

def box (x : Samples p) := {y | ∀ i, y ∈ slab p a i x}

theorem inside (x : Samples p) : x ∈ box p a x := fun _ => rfl

theorem shape (x : Samples p) : rectangle p (box p a x) := by
  intro i y hy z hz j
  by_cases e : j = i
  · subst j
    simpa only [slab,Set.mem_setOf_eq,value,replace,Function.update_self] using hz i
  simpa only [slab,Set.mem_setOf_eq,value,replace,Function.update_of_ne e] using hy j

theorem swap (x : Samples p) (i : Fin m)
    (y : Samples p) (hy : y ∈ box p a x)
    (z : Samples p) (hz : z ∈ slab p a i x) :
    replace p i y z ∈ box p a x ∧ replace p i z y ∈ slab p a i x := by
  constructor
  · intro j
    by_cases e : j = i
    · subst j
      simpa only [slab,Set.mem_setOf_eq,value,replace,Function.update_self] using hz
    simpa only [slab,Set.mem_setOf_eq,value,replace,Function.update_of_ne e] using hy j
  simpa only [slab,Set.mem_setOf_eq,value,replace,Function.update_self] using hy i

theorem product_mass (i : Fin m) (x y z : Samples p) :
    weight (Narrow.copies p) (box p a x) (replace p i y z) *
      weight (Narrow.copies p) (slab p a i x) (replace p i z y) =
    weight (Narrow.copies p) (box p a x) y * weight (Narrow.copies p) (slab p a i x) z := by
  let A := box p a x
  let B := slab p a i x
  have e : replace p i y z ∈ A ∧ replace p i z y ∈ B ↔ y ∈ A ∧ z ∈ B := by
    refine ⟨fun h => ?_,fun h => swap p a x i _ h.1 _ h.2⟩
    simpa only [recover] using swap p a x i _ h.1 _ h.2
  have w (r s) : weight (Narrow.copies p) A r * weight (Narrow.copies p) B s =
      if r ∈ A ∧ s ∈ B then (Narrow.copies p).real {r} * (Narrow.copies p).real {s} else 0 := by
    rw [restricted,restricted]
    by_cases h : r ∈ A <;> by_cases t : s ∈ B <;> simp [h,t]
  rw [w,w]
  simp only [e,preserve]

theorem crossing (i : Fin m) (x : Samples p) (f : E → ℝ) :
    (∫ y in box p a x, f (value p i y) ∂Narrow.copies p) *
      (Narrow.copies p).real (slab p a i x) =
    (Narrow.copies p).real (box p a x) *
      (∫ y in slab p a i x, f (value p i y) ∂Narrow.copies p) := by
  have one (C : Set (Samples p)) :
      (Narrow.copies p).real C = ∫ _ in C, (1:ℝ) ∂Narrow.copies p := by
    rw [setIntegral_const,smul_eq_mul,mul_one]
  rw [one,one,mixed,mixed]
  refine Fintype.sum_equiv (exchange p i) _ _ ?_
  rintro ⟨y,z⟩
  change _ = weight _ _ (replace p i y z) * weight _ _ (replace p i z y) *
    (1 * f (value p i (replace p i z y)))
  rw [product_mass]
  simp only [value,replace,Function.update_self,one_mul,mul_one]

end CutOverlaps.Dictionary.Rectangle

/-! The conditional expectation inside a product cell
is the actual one-coordinate cell average. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Rectangle

variable {E L : Type*} {m : ℕ} (p : Fin m → Law E)
    (a : Fin m → E → L) (i : Fin m) (x : Samples p)

theorem single (f : E → ℝ) :
    (∫ y in slab p a i x, f (value p i y) ∂Narrow.copies p) =
      ∑ j, Cell.part (p i) (a i) (value p i x) j*f ((p i).value j) := by
  let r := value p i x
  let g (j : Fin (p i).size) := if a i ((p i).value j) = a i r then f ((p i).value j) else 0
  have push : MeasurePreserving (fun y : Samples p => y i) (Narrow.copies p) (p i).mass :=
    measurePreserving_eval (fun j => (p j).mass) i
  have e : (∫ j, g j ∂(Narrow.copies p).map (fun y => y i)) =
      ∫ y, g (y i) ∂Narrow.copies p :=
    integral_map push.measurable.aemeasurable (Integrable.of_finite (f := g)).aestronglyMeasurable
  rw [push.map_eq,(p i).integrate] at e
  rw [←integral_indicator (Set.toFinite _).measurableSet]
  have eq : (slab p a i x).indicator (fun y => f (value p i y)) = fun y => g (y i) := by
    funext y
    simp only [slab,Set.indicator,Set.mem_setOf_eq,g,r,value]
    rfl
  rw [eq,←e]
  exact sum_congr rfl fun j _ => by
    simp only [Cell.part,g,r,mul_ite,ite_mul,mul_zero,zero_mul]

theorem one :
    (Narrow.copies p).real (slab p a i x) = Cell.size (p i) (a i) (value p i x) := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using single p a i x (fun _ => 1)

theorem live : 0 < (Narrow.copies p).real (box p a x) := by
  have pos : 0 < (Narrow.copies p).real {x} := by
    rw [Narrow.atom]
    exact prod_pos fun j _ => (p j).positive _
  exact pos.trans_le (measureReal_mono (Set.singleton_subset_iff.mpr (inside p a x)))

theorem average (f : E → ℝ) :
    Predict.mean (Narrow.copies p) (box p a x) (fun y => f (value p i y)) =
      Cell.average (p i) (a i) f (value p i x) := by
  have h := crossing p a i x f
  rw [single,one] at h
  refine (div_eq_div_iff (live p a x).ne' (Cell.positive (p i) (a i) (x i)).ne').mpr ?_
  exact h.trans (mul_comm _ _)

theorem by_value (f : E → ℝ) (h : Samples p → ℝ)
    (agree : ∀ y ∈ box p a x, h y = f (value p i y)) :
    Predict.mean (Narrow.copies p) (box p a x) h =
      Cell.average (p i) (a i) f (value p i x) := by
  rw [←average p a i x f]
  unfold Predict.mean
  rw [setIntegral_congr_fun (Set.toFinite _).measurableSet
    (show Set.EqOn h (fun y => f (value p i y)) (box p a x) from fun y hy => agree y hy)]

end CutOverlaps.Dictionary.Rectangle
