import CutOverlaps.OddsChoice
import CutOverlaps.RotationLevels
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Average over a real threshold using a finite reading of a
general sample space. No regularity in the parameter beyond
integrability on each individual cell is needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}


theorem integral_rows (P : Cells Ω) {f : Ω → ℝ} (known : P.Known f) :
    (∫ z, f z ∂μ) = ∑ U ∈ P.parts, ∫ z in U, f z ∂μ := by
  simpa only [setIntegral_univ,univ_inter] using
    P.integral_sum μ MeasurableSet.univ (known.integrable μ)

theorem average (P : Cells Ω) (F : ℝ → Ω → ℝ) (f : Ω → ℝ)
    (known : ∀ t, P.Known (F t)) (simple : P.Known f)
    (nn : ∀ t x, 0 ≤ F t x) (ok : ∀ x, Integrable (fun t => F t x))
    (bill : ∀ x, (∫ t, F t x) ≤ f x) (a w : ℝ) (pos : 0 < w) :
    ∃ t ∈ Icc a (a+w), w * (∫ z, F t z ∂μ) ≤ ∫ z, f z ∂μ := by
  let row := fun U : Set Ω => fun t : ℝ => ∫ z in U, F t z ∂μ
  have each (U : Set Ω) (hu : U ∈ P.parts) :
      Integrable (row U) ∧ (∫ t, row U t) ≤ ∫ z in U, f z ∂μ := by
    obtain ⟨x,hx⟩ := P.represented hu
    have eq (g : Ω → ℝ) (h : P.Known g) : (∫ z in U, g z ∂μ) = μ.real U * g x := by
      have same : EqOn g (fun _ => g x) U :=
        fun z hz => h x z (by rw [hx]; exact hz)
      rw [setIntegral_congr_fun (P.part_meas hu) same,setIntegral_const,smul_eq_mul]
    have id : row U = fun t => μ.real U * F t x := funext fun t => eq _ (known t)
    rw [id,integral_const_mul,eq f simple]
    exact ⟨(ok x).const_mul _,mul_le_mul_of_nonneg_left (bill x) measureReal_nonneg⟩
  have valid (U : Set Ω) (hu : U ∈ P.parts) := (each U hu).1
  have pay : (∫ t, ∑ U ∈ P.parts, row U t) ≤ ∫ z, f z ∂μ := by
    rw [integral_finset_sum _ valid,integral_rows μ P simple]
    exact Finset.sum_le_sum fun U hu => (each U hu).2
  obtain ⟨t,ht,low⟩ := Odds.window _ (fun t => Finset.sum_nonneg fun U _ =>
    integral_nonneg (nn t)) (integrable_finset_sum _ valid) a w pos
  refine ⟨t,ht,?_⟩
  rw [integral_rows μ P (known t)]
  exact low.trans pay

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! A separating threshold charges the inverse square root of
the actual gap. Its exact integral over the threshold is the
square root of that gap. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh


def passage (x y : ℝ) := Ico (min x y) (max x y)

def charge (x y t : ℝ) :=
  (passage x y).indicator (fun _ => (Real.sqrt |x-y|)⁻¹) t

def flagAt (x t : ℝ) : Bool := decide (x ≤ t)

theorem charge_nn (x y t : ℝ) : 0 ≤ charge x y t :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) _

theorem charge_int (x y : ℝ) : Integrable (charge x y) :=
  (integrableOn_const (measure_Ico_lt_top (a := min x y) (b := max x y)).ne).integrable_indicator
    measurableSet_Ico

theorem charge_mean (x y : ℝ) : (∫ t, charge x y t) = Real.sqrt |x-y| := by
  have width : max x y - min x y = |x-y| := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,min_eq_left h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    rw [max_eq_left h,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
  unfold charge passage
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,
    Real.volume_real_Ico_of_le min_le_max,width]
  rcases (Real.sqrt_nonneg |x-y|).eq_or_lt with z|pos
  · rw [←z,inv_zero,mul_zero]
  rw [←div_eq_mul_inv,div_eq_iff pos.ne',←sq,Real.sq_sqrt (abs_nonneg _)]

theorem charge_paid {x y t : ℝ} (different : flagAt x t ≠ flagAt y t) :
    1 ≤ |x-y| * charge x y t ^ 2 := by
  have cross : x ≤ t ∧ t < y ∨ y ≤ t ∧ t < x := by
    by_cases a : x ≤ t <;> by_cases b : y ≤ t <;> simp [flagAt,a,b] at different
    · exact Or.inl ⟨a,lt_of_not_ge b⟩
    exact Or.inr ⟨b,lt_of_not_ge a⟩
  have mem : t ∈ passage x y := by
    rcases cross with ⟨a,b⟩|⟨a,b⟩
    · exact ⟨(min_le_left _ _).trans a,b.trans_le (le_max_right _ _)⟩
    exact ⟨(min_le_right _ _).trans a,b.trans_le (le_max_left _ _)⟩
  have ne : x ≠ y := by rintro rfl; exact different rfl
  rw [charge,indicator_of_mem mem,inv_pow,Real.sq_sqrt (abs_nonneg _),
    mul_inv_cancel₀ (abs_pos.mpr (sub_ne_zero.mpr ne)).ne']

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! The same finite word reading is used for both points, even
when the measure lies on two copies of the full path space. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}


def both (W : Cells Ω) : Cells (Ω × Ω) where
  atPoint p := W.atPoint p.1 ×ˢ W.atPoint p.2
  mem p := ⟨W.mem _,W.mem _⟩
  stable := fun _ _ h => by rw [W.stable h.1,W.stable h.2]
  meas p := (W.meas p.1).prod (W.meas p.2)
  finite := (W.finite.image2 Set.prod W.finite).subset
    (by rintro _ ⟨x,rfl⟩; exact ⟨_,mem_range_self _,_,mem_range_self _,rfl⟩)

omit [IsFiniteMeasure μ] in
theorem choose_one {x : Ω → ℝ} (known : W.Known x) (ν : Measure (Ω × Ω)) [IsFiniteMeasure ν]
    (a : ℝ) :
    ∃ t ∈ Icc a (a+1/8),
      (∫ p, charge (x p.1) (x p.2) t ∂ν) ≤ 8 * ∫ p, Real.sqrt |x p.1 - x p.2| ∂ν := by
  have left (t : ℝ) : (both W).Known (fun p => charge (x p.1) (x p.2) t) := by
    intro p q hq
    simp only [known p.1 q.1 hq.1,known p.2 q.2 hq.2]
  have right : (both W).Known (fun p => Real.sqrt |x p.1 - x p.2|) := by
    intro p q hq
    simp only [known p.1 q.1 hq.1,known p.2 q.2 hq.2]
  obtain ⟨t,ht,low⟩ := average ν (both W) (fun t p => charge (x p.1) (x p.2) t)
    _ left right (fun _ _ => charge_nn _ _ _) (fun _ => charge_int _ _)
    (fun _ => (charge_mean _ _).le) a (1/8) (by norm_num)
  exact ⟨t,ht,by linarith only [low]⟩

theorem pair_budget {x w : Ω → ℝ} (known : W.Known x)
    (ok : Integrable w μ) (mD : MeasurableSet D)
    (bound : ∀ a ∈ D, ∀ b ∈ D, Real.sqrt |x a - x b| ≤ w a + w b) :
    (∫ p in D ×ˢ D, Real.sqrt |x p.1 - x p.2| ∂μ.prod μ) ≤
      2 * μ.real D * (∫ z in D, w z ∂μ) := by
  have right : (both W).Known (fun p => Real.sqrt |x p.1 - x p.2|) := by
    intro p q hq
    simp only [known p.1 q.1 hq.1,known p.2 q.2 hq.2]
  rw [←Measure.prod_restrict]
  let ν := μ.restrict D
  have a : Integrable (fun p : Ω × Ω => w p.1) (ν.prod ν) := ok.integrableOn.comp_fst ν
  have b : Integrable (fun p : Ω × Ω => w p.2) (ν.prod ν) := ok.integrableOn.comp_snd ν
  have le : (∫ p, Real.sqrt |x p.1 - x p.2| ∂ν.prod ν) ≤ ∫ p, w p.1 + w p.2 ∂ν.prod ν := by
    refine integral_mono_ae (right.integrable _) (a.add b) ?_
    have mem : ∀ᵐ p ∂ν.prod ν, p ∈ D ×ˢ D := by
      unfold ν
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (mD.prod mD)
    filter_upwards [mem] with p hp using bound p.1 hp.1 p.2 hp.2
  refine le.trans_eq ?_
  rw [integral_add a b,integral_prod_symm _ a,integral_prod _ b]
  change (∫ _ in D, ∫ z in D, w z ∂μ ∂μ) + (∫ _ in D, ∫ z in D, w z ∂μ ∂μ) = _
  rw [setIntegral_const,smul_eq_mul]
  ring

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! Sixteen independent choices in adjacent windows suffice for
a contraction by four on a parent of diameter one. The coordinates
are centered at one of its own points. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh


def start (a : ℝ) (k : Fin 16) := a + (k.val:ℝ)/8

def legal (a : ℝ) (t : Fin 16 → ℝ) :=
  ∀ k, t k ∈ Icc (start a k) (start a k + 1/8)

theorem legal.ordered {a x y : ℝ} {t : Fin 16 → ℝ}
    (h : legal a t) (low : a ≤ x) (high : y ≤ a+2)
    (same : ∀ k, flagAt x (t k) = flagAt y (t k)) :
    y - x ≤ 1/4 := by
  by_contra! large
  have lo : 0 ≤ 8*(x-a) := by linarith only [low]
  have u := Nat.ceil_lt_add_one lo
  have v := Nat.le_ceil (8*(x-a))
  have cap : ⌈8*(x-a)⌉₊ < 16 := by
    exact_mod_cast (show (⌈8*(x-a)⌉₊:ℝ) < 16 by linarith only [u,high,large])
  let k : Fin 16 := ⟨_,cap⟩
  obtain ⟨b,c⟩ := h k
  unfold start at b c
  have val : k.val = ⌈8*(x-a)⌉₊ := rfl
  rw [val] at b c
  have one : x ≤ t k := by linarith only [b,v]
  have two : ¬ y ≤ t k := by linarith only [c,u,large]
  have eq := same k
  simp only [flagAt,one,two,decide_true,decide_false,Bool.true_eq_false] at eq

theorem legal.width {a x y : ℝ} {t : Fin 16 → ℝ}
    (h : legal a t) (left : x ∈ Icc a (a+2)) (right : y ∈ Icc a (a+2))
    (same : ∀ k, flagAt x (t k) = flagAt y (t k)) :
    |x-y| ≤ 1/4 := by
  rw [abs_sub_le_iff]
  exact ⟨h.ordered right.1 left.2 (fun k => (same k).symm),h.ordered left.1 right.2 same⟩

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! All scalar threshold answers are bundled into one child.
A pair of different answers has an actual coordinate gap whose
inverse square root was charged. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}

variable (x : J → Ω → ℝ) (θ : J → Fin 16 → ℝ)


abbrev Tags (J : Type*) := J × Fin 16 → Bool

def answer (z : Ω) : Tags J := fun a => flagAt (x a.1 z) (θ a.1 a.2)

theorem answer_follows (h : ∀ j, W.Known (x j))
    (z y : Ω) (mem : y ∈ W.atPoint z) :
    answer x θ y = answer x θ z := by
  funext a
  exact congrArg (fun z => flagAt z (θ a.1 a.2)) (h a.1 z y mem)

variable [Fintype J]

def price (p : Ω × Ω) :=
  ∑ j, ∑ k, charge (x j p.1) (x j p.2) (θ j k)

omit [MeasurableSpace Ω] in
theorem price_nn (p : Ω × Ω) : 0 ≤ price x θ p :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => charge_nn _ _ _

theorem price_simple (h : ∀ j, W.Known (x j)) : (both W).Known (price x θ) := by
  intro p q hq
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    simp only [h j p.1 q.1 hq.1,h j p.2 q.2 hq.2]

omit [MeasurableSpace Ω] in
theorem disagreement {z y : Ω} (diff : answer x θ z ≠ answer x θ y) :
    ∃ j, 1 ≤ |x j z - x j y| * price x θ (z,y) ^ 2 := by
  obtain ⟨⟨j,k⟩,ne⟩ := Function.ne_iff.mp diff
  have changed : flagAt (x j z) (θ j k) ≠ flagAt (x j y) (θ j k) := ne
  have partialCost : charge (x j z) (x j y) (θ j k) ≤
      ∑ l, charge (x j z) (x j y) (θ j l) :=
    Finset.single_le_sum (fun _ _ => charge_nn _ _ _) (Finset.mem_univ k)
  have cap : (∑ l, charge (x j z) (x j y) (θ j l)) ≤ price x θ (z,y) :=
    Finset.single_le_sum (f := fun a => ∑ l, charge (x a z) (x a y) (θ a l))
      (fun _ _ => Finset.sum_nonneg fun _ _ => charge_nn _ _ _) (Finset.mem_univ j)
  refine ⟨j,(charge_paid changed).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (charge_nn _ _ _)
    (partialCost.trans cap) _) (abs_nonneg _)

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! Add a finite label that may use the current history. The arity
bound counts only the new answers. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}

variable {T : Type*} [Fintype T] (P : Cells Ω) (f : Ω → T)
    (read : ∀ x y, y ∈ W.atPoint x → f y = f x)

include read in
omit [Fintype T] in
theorem label_meas (a : T) : MeasurableSet {x | f x = a} := by
  apply Angles.cells_measurable W
  intro x hx y hy
  exact (read x y hy).trans hx

def labelled (read : ∀ x y, y ∈ W.atPoint x → f y = f x) :=
  P.pair (Cells.byLabel f (label_meas f read) (Set.finite_univ.subset (subset_univ _)))

theorem labelled_at (x y : Ω) :
    y ∈ (labelled P f read).atPoint x ↔ y ∈ P.atPoint x ∧ f y = f x := Iff.rfl

theorem labelled_refines : (labelled P f read).refines P := fun _ => inter_subset_left

theorem labelled_by (h : W.refines P) : W.refines (labelled P f read) :=
  fun x y hy => ⟨h x hy,read x y hy⟩

theorem labelled_list : Lists (labelled P f read) P (Fintype.card T) := by
  intro x
  let labels := fun a : T => P.atPoint x ∩ {z | f z = a}
  refine ⟨Finset.univ.image labels,Finset.card_image_le.trans_eq Finset.card_univ,?_⟩
  intro y hy
  refine Finset.mem_image.mpr ⟨f y,Finset.mem_univ _,?_⟩
  change P.atPoint x ∩ {z | f z = f y} = P.atPoint y ∩ {z | f z = f y}
  rw [P.stable hy]

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! Choose every threshold separately on one parent. The proof uses
the actual pair law and the same integrable pointwise weights on all
parents of a given layer. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}

variable [Fintype J] (x : J → Ω → ℝ)

theorem choose_parent (h : ∀ j, W.Known (x j)) (mD : MeasurableSet D) (live : D.Nonempty)
    {w : Ω → ℝ} (ok : Integrable w μ)
    (size : ∀ j, ∀ z ∈ D, ∀ y ∈ D, |x j z - x j y| ≤ 1)
    (weight : ∀ j, ∀ z ∈ D, ∀ y ∈ D, Real.sqrt |x j z - x j y| ≤ w z + w y) :
    ∃ θ : J → Fin 16 → ℝ,
      (∀ z ∈ D, ∀ y ∈ D, answer x θ z = answer x θ y →
        ∀ j, |x j z - x j y| ≤ 1/4) ∧
      (∫ p in D ×ˢ D, price x θ p ∂μ.prod μ) ≤
        256 * Fintype.card J * μ.real D * (∫ z in D, w z ∂μ) := by
  obtain ⟨o,ho⟩ := live
  let a := fun j => x j o - 1
  let ν := (μ.prod μ).restrict (D ×ˢ D)
  have pick (j : J) (k : Fin 16) := choose_one (h j) ν (start (a j) k)
  choose θ spot low using pick
  refine ⟨θ,?_,?_⟩
  · intro z hz y hy same j
    have loc (b) (hb : b ∈ D) : x j b ∈ Icc (a j) (a j + 2) := by
      obtain ⟨u,v⟩ := abs_le.mp (size j b hb o ho)
      exact ⟨by unfold a; linarith only [u],by unfold a; linarith only [v]⟩
    have legalθ : legal (a j) (θ j) := spot j
    exact legalθ.width (loc z hz) (loc y hy) (fun k => congrFun same (j,k))
  let F := fun (j : J) (k : Fin 16) (p : Ω × Ω) =>
    charge (x j p.1) (x j p.2) (θ j k)
  have valid (j : J) (k : Fin 16) : Integrable (F j k) ν := by
    have known : (both W).Known (F j k) := by
      intro p q hq
      simp only [F,h j p.1 q.1 hq.1,h j p.2 q.2 hq.2]
    exact known.integrable _
  have each (j : J) (k : Fin 16) :
      (∫ p, F j k p ∂ν) ≤ 8 * (2 * μ.real D * (∫ z in D, w z ∂μ)) :=
    (low j k).trans (mul_le_mul_of_nonneg_left (pair_budget μ (h j) ok mD (weight j))
      (by norm_num))
  change (∫ p, ∑ j, ∑ k, F j k p ∂ν) ≤ _
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ (fun k _ => valid j k))]
  simp_rw [integral_finset_sum _ (fun k _ => valid _ k)]
  refine (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => each j k).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! One complete history-dependent refinement, with its total
inverse square-root price under the actual word law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}

open Rare
variable [Fintype J]

def breadth (J : Type*) [Fintype J] := Fintype.card (Tags J)

structure Valid (W P Q : Cells Ω) (x : J → Ω → ℝ) (w : Ω → ℝ)
    (K : Ω × Ω → ℝ) : Prop where
  nest : Q.refines P
  read : W.refines Q
  width : Lists Q P (breadth J)
  nonnegative : ∀ p, 0 ≤ K p
  integrable : Integrable K (μ.prod μ)
  small : ∀ z, ∀ y ∈ Q.atPoint z, ∀ j, |x j z - x j y| ≤ 1/4
  charged : ∀ z, ∀ y ∈ P.atPoint z, Q.atPoint z ≠ Q.atPoint y →
    ∃ j, 1 ≤ |x j z - x j y| * K (z,y)^2
  total : (∑ D ∈ P.parts, pairPrice μ K D) ≤ 256 * Fintype.card J * ∫ z, w z ∂μ

omit [IsFiniteMeasure μ] in
theorem sum_price {w : Ω → ℝ} (nn : ∀ z, 0 ≤ w z) (ok : Integrable w μ)
    (P : Cells Ω) (K : Ω × Ω → ℝ) {C : ℝ} (pos : 0 ≤ C)
    (rows : ∀ D ∈ P.parts, (∫ p in D ×ˢ D, K p ∂μ.prod μ) ≤
      C * μ.real D * (∫ z in D, w z ∂μ)) :
    (∑ D ∈ P.parts, pairPrice μ K D) ≤ C * ∫ z, w z ∂μ := by
  have eq : (∫ z, w z ∂μ) = ∑ D ∈ P.parts, ∫ z in D, w z ∂μ := by
    simpa only [setIntegral_univ,univ_inter] using P.integral_sum μ MeasurableSet.univ ok
  rw [eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun D hd => ?_
  rw [pairPrice]
  rcases (measureReal_nonneg (μ := μ) (s := D)).eq_or_lt with z|live
  · rw [←z,div_zero]
    exact mul_nonneg pos (integral_nonneg nn)
  rw [div_le_iff₀ live,mul_right_comm]
  exact rows D hd

theorem refine_parent (x : J → Ω → ℝ) (h : ∀ j, W.Known (x j)) (prev : W.refines P)
    {w : Ω → ℝ} (nn : ∀ z, 0 ≤ w z) (ok : Integrable w μ)
    (size : ∀ z, ∀ y ∈ P.atPoint z, ∀ j, |x j z - x j y| ≤ 1)
    (weight : ∀ z, ∀ y ∈ P.atPoint z, ∀ j, Real.sqrt |x j z - x j y| ≤ w z + w y) :
    ∃ Q K, Valid μ W P Q x w K := by
  have live (D) (hd : D ∈ P.parts) : D.Nonempty := by
    obtain ⟨z,rfl⟩ := P.represented hd
    exact ⟨z,P.mem z⟩
  have pick (D) (hd : D ∈ P.parts) := choose_parent μ x h (P.part_meas hd) (live D hd) ok
    (fun j z hz y hy => size z y (by rw [P.eq_of_mem hd hz]; exact hy) j)
    (fun j z hz y hy => weight z y (by rw [P.eq_of_mem hd hz]; exact hy) j)
  choose! θ shrink low using pick
  let f := fun z => answer x (θ (P.atPoint z)) z
  have read : ∀ z y, y ∈ W.atPoint z → f y = f z := by
    intro z y hy
    unfold f
    rw [P.stable (prev z hy)]
    exact answer_follows x _ h z y hy
  let Q := labelled P f read
  let K := fun p : Ω × Ω => price x (θ (P.atPoint p.1)) p
  have simple : (both W).Known K := by
    intro p q hq
    unfold K
    rw [P.stable (prev p.1 hq.1)]
    exact price_simple x _ h p q hq
  refine ⟨Q,K,⟨labelled_refines _ _ _,labelled_by _ _ _ prev,labelled_list _ _ _,
    fun p => price_nn _ _ _,simple.integrable _,?_,?_,?_⟩⟩
  · intro z y hy
    obtain ⟨side,eq⟩ := (labelled_at P f read z y).mp hy
    unfold f at eq
    rw [P.stable side] at eq
    exact shrink _ (P.finite.mem_toFinset.mpr (mem_range_self z)) z (P.mem z) y side eq.symm
  · intro z y hy ne
    apply disagreement x (θ (P.atPoint z))
    intro eq
    apply ne
    apply Eq.symm
    apply Q.stable
    apply (labelled_at P f read z y).mpr
    refine ⟨hy,?_⟩
    unfold f
    rw [P.stable hy,eq]
  · apply sum_price μ nn ok P K (by positivity)
    intro D hd
    have same : EqOn K (price x (θ D)) (D ×ˢ D) := by
      intro p hp
      unfold K
      rw [P.eq_of_mem hd hp.1]
    have md := P.part_meas hd
    rw [setIntegral_congr_fun (md.prod md) same]
    exact low D hd

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! At every level, the incoming cells have diameter at most one in
scaled coordinates. The new answer localizes them at the next level. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

variable {Ω J : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {P W : Cells Ω} {B D : Set Ω}

variable (X : J → Ω → ℝ)

def scaled (ℓ : ℕ) (j : J) (z : Ω) := 4^ℓ * X j z

def fine (P : Cells Ω) (ℓ : ℕ) :=
  ∀ z, ∀ y ∈ P.atPoint z, ∀ j, 4^ℓ * |X j z - X j y| ≤ 1

def controlled (P : Cells Ω) (ℓ : ℕ) (w : Ω → ℝ) :=
  ∀ z, ∀ y ∈ P.atPoint z, ∀ j, Real.sqrt (4^ℓ * |X j z - X j y|) ≤ w z + w y

omit [MeasurableSpace Ω] in
theorem difference (ℓ : ℕ) (j : J) (z y : Ω) :
    |scaled X ℓ j z - scaled X ℓ j y| = 4^ℓ * |X j z - X j y| := by
  rw [scaled,scaled,←mul_sub,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 4^ℓ)]

theorem fine.mono {X : J → Ω → ℝ} {P Q : Cells Ω} {ℓ : ℕ} (h : fine X P ℓ) (r : Q.refines P) :
    fine X Q ℓ := fun z y hy => h z y (r z hy)

theorem controlled.mono {X : J → Ω → ℝ} {P Q : Cells Ω} {ℓ : ℕ} {w : Ω → ℝ}
    (h : controlled X P ℓ w) (r : Q.refines P) :
    controlled X Q ℓ w := fun z y hy => h z y (r z hy)

variable [Fintype J]

omit [IsFiniteMeasure μ] in
theorem Valid.next {X : J → Ω → ℝ} {ℓ : ℕ} {Q : Cells Ω} {w : Ω → ℝ} {K : Ω × Ω → ℝ}
    (h : Valid μ W P Q (scaled X ℓ) w K) : fine X Q (ℓ+1) := by
  intro z y hy j
  have small := h.small z y hy j
  rw [difference] at small
  rw [pow_succ]
  linarith only [small]

theorem refine_level (known : ∀ j, W.Known (X j)) (prev : W.refines P)
    {ℓ : ℕ} {w : Ω → ℝ} (nn : ∀ z, 0 ≤ w z) (ok : Integrable w μ)
    (size : fine X P ℓ) (weight : controlled X P ℓ w) :
    ∃ Q K, Valid μ W P Q (scaled X ℓ) w K := by
  apply refine_parent μ _ _ prev nn ok
  · intro z y hy j
    rw [difference]
    exact size z y hy j
  · intro z y hy j
    rw [difference]
    exact weight z y hy j
  · intro j z y hy
    exact congrArg (fun r => 4^ℓ * r) (known j z y hy)

end Mesh
end CutOverlaps.Dictionary.MetricCode
end

/-! Apply the adaptive refinement to the genuine matrix coefficients
of the normalized similarities, including the translation column. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Set
open scoped Classical
namespace CutOverlaps.Dictionary.MetricCode
open Cells
namespace Mesh

open Transfer Levels
variable {A K R : Type*} [Fintype K] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (s : A → RatioMark K) (c : A → Space K)
    (E : Space K →ₗ[ℝ] (R → ℝ))


def readings (n : ℕ) (u : R × Option K) (z : Path A) := entry s c E n z u.1 u.2

theorem known (n : ℕ) (u : R × Option K) : (words A n).Known (readings s c E n u) := by
  intro z y hy
  have e : block 0 n y = block 0 n z := hy
  rw [readings,readings,entry,entry,multiply_depends s n e,Natural.same_translation e]

variable [Fintype R] (μ : Measure (Path A)) [IsFiniteMeasure μ]
    {P Q : Cells (Path A)} {n ℓ : ℕ} {w : Path A → ℝ} {g : Path A × Path A → ℝ}

omit [IsFiniteMeasure μ] in
theorem split_price (h : Valid μ (words A n) P Q (scaled (readings s c E n) ℓ) w g)
    (size : fine (readings s c E n) P ℓ) {D : Set (Path A)} (hd : D ∈ P.parts) :
    splits s c E n ℓ Q D g := by
  intro x hx y hy ne
  have inside : y ∈ P.atPoint x := by rw [P.eq_of_mem hd hx]; exact hy
  obtain ⟨⟨i,j⟩,charged⟩ := h.charged x y inside ne
  rw [difference] at charged
  exact ⟨i,j,size x y inside (i,j),charged⟩

theorem choose_moving (word : (words A n).refines P)
    (size : fine (readings s c E n) P ℓ)
    (nn : ∀ z, 0 ≤ w z) (ok : Integrable w μ)
    (weight : controlled (readings s c E n) P ℓ w) :
    ∃ Q g, Valid μ (words A n) P Q (scaled (readings s c E n) ℓ) w g ∧
      fine (readings s c E n) Q (ℓ+1) ∧
      ∀ D ∈ P.parts, splits s c E n ℓ Q D g := by
  obtain ⟨Q,g,h⟩ := refine_level μ _ (known s c E n) word nn ok size weight
  exact ⟨Q,g,h,h.next,fun _ hd => split_price s c E μ h size hd⟩

end Mesh
end CutOverlaps.Dictionary.MetricCode
end
