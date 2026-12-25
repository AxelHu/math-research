import CutOverlaps.RotationRegular
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Bi-invariant group distances and normalized Haar measure. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular

class Bi (Γ : Type*) [Group Γ] [MetricSpace Γ] : Prop where
  left : ∀ a x y : Γ, dist (a*x) (a*y) = dist x y
  right : ∀ a x y : Γ, dist (x*a) (y*a) = dist x y

scoped instance bi_sub {K : Type*} [Fintype K] (H : Subgroup (Turn K)) : Bi H where
  left a x y := Rotor.left a.val x.val y.val
  right a x y := Rotor.right a.val x.val y.val

section Basic

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [Bi Γ]

theorem inv_dist (x y : Γ) : dist x⁻¹ y⁻¹ = dist x y := by
  rw [←Bi.left x,←Bi.right y,mul_inv_cancel,one_mul,mul_assoc,inv_mul_cancel,mul_one,dist_comm]

theorem inv_one_dist (x : Γ) : dist x⁻¹ 1 = dist x 1 := by
  simpa only [inv_one] using inv_dist x 1

theorem divide_dist (x y : Γ) : dist (x*y⁻¹) 1 = dist x y := by
  simpa only [mul_inv_cancel] using Bi.right y⁻¹ x y

end Basic

section Haar

variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]

def haar (Γ : Type*) [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ] : Measure Γ :=
  Measure.haarMeasure (⟨⟨univ,isCompact_univ⟩,by simp⟩ : TopologicalSpace.PositiveCompacts Γ)

scoped instance haar_prob : IsProbabilityMeasure (haar Γ) where
  measure_univ := Measure.haarMeasure_self
    (K₀ := ⟨⟨univ,isCompact_univ⟩,by simp⟩)

scoped instance haar_haar : (haar Γ).IsHaarMeasure := by
  unfold haar
  infer_instance

scoped instance right (μ : Measure Γ) [μ.IsHaarMeasure] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let f : Γ →* Γ := (MulAut.conj g⁻¹).toMonoidHom
    have co : Continuous f := by
      change Continuous (fun a => g⁻¹*a*(g⁻¹)⁻¹)
      fun_prop
    have onto : Function.Surjective f := (MulAut.conj g⁻¹).surjective
    have p : MeasurePreserving f μ μ := MonoidHom.measurePreserving co onto rfl
    have e : (fun a => g*a) ∘ f = (fun a => a*g) := by
      funext x
      change g * (g⁻¹*x*(g⁻¹)⁻¹) = x*g
      group
    have mp := (measurePreserving_mul_left μ g).comp p
    rw [e] at mp
    exact mp.map_eq

end Haar

end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! Compactly supported radial cones. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular

variable {Γ : Type*} [MetricSpace Γ] {r : ℝ} {x y z : Γ}

def bump (r : ℝ) (x y : Γ) := max 0 (1 - dist x y / r)

theorem bump_cont (r : ℝ) (x : Γ) : Continuous (bump r x) :=
  continuous_const.max (continuous_const.sub ((continuous_const.dist continuous_id).div_const _))

theorem bump_symm (r : ℝ) (x y : Γ) : bump r x y = bump r y x := by
  simp only [bump,dist_comm]

theorem bump_nn (r : ℝ) (x y : Γ) : 0 ≤ bump r x y := le_max_left _ _

theorem bump_le (pr : 0 < r) (x y : Γ) : bump r x y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (div_nonneg dist_nonneg pr.le))

theorem bump_zero (pr : 0 < r) (le : r ≤ dist x y) : bump r x y = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div pr).mpr le))

theorem bump_high (pr : 0 < r) (le : dist x y ≤ r/2) : 1/2 ≤ bump r x y := by
  have d := div_le_div_of_nonneg_right le pr.le
  have h : r/2/r = 1/2 := by field_simp
  exact le_max_of_le_right (by linarith only [h,d])

theorem bump_cost (pr : 0 < r) (x y z : Γ) :
    bump r x y - bump r x z ≤ dist y z / r := by
  rw [sub_le_iff_le_add]
  refine max_le (add_nonneg (div_nonneg dist_nonneg pr.le) (bump_nn _ _ _)) ?_
  have le := div_le_div_of_nonneg_right (dist_triangle x y z) pr.le
  rw [add_div] at le
  have low : 1 - dist x z / r ≤ bump r x z := le_max_right _ _
  linarith only [le,low]

theorem bump_lip (pr : 0 < r) (x y z : Γ) :
    |bump r x y - bump r x z| ≤ dist y z / r := by
  rw [abs_sub_le_iff]
  exact ⟨bump_cost pr _ _ _,by simpa only [dist_comm z y] using bump_cost pr x z y⟩


end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! Normalize a cone by Haar mass, independent of its center. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

def weight (r : ℝ) := ∫ y, bump r (1 : Γ) y ∂μ

def cone (r : ℝ) (x y : Γ) := bump r x y / weight μ r

omit [Bi Γ] [IsProbabilityMeasure μ] [IsTopologicalGroup Γ] in
theorem weight_pos (r : ℝ) : 0 < weight μ r := by
  refine (bump_cont r 1).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.of_compactSpace _) (bump_nn r 1) (x := 1) ?_
  simp [bump]

omit [IsProbabilityMeasure μ] [CompactSpace Γ] in
theorem bump_mean (r : ℝ) (x : Γ) : (∫ y, bump r x y ∂μ) = weight μ r := by
  rw [←integral_mul_left_eq_self (bump r x) x,weight]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change bump r x (x*y) = _
  have eq : dist x (x*y) = dist 1 y := by simpa only [mul_one] using Bi.left x 1 y
  simp only [bump,eq]

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ]
    [BorelSpace Γ] [IsTopologicalGroup Γ] in
theorem cone_symm (r : ℝ) (x y : Γ) : cone μ r x y = cone μ r y x :=
  congrArg (· / weight μ r) (bump_symm _ _ _)

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ]
    [BorelSpace Γ] [IsTopologicalGroup Γ] in
theorem cone_cont (r : ℝ) (x : Γ) : Continuous (cone μ r x) :=
  (bump_cont _ _).div_const _

omit [Bi Γ] [IsProbabilityMeasure μ] [IsTopologicalGroup Γ] in
theorem cone_nn (r : ℝ) (x y : Γ) : 0 ≤ cone μ r x y :=
  div_nonneg (bump_nn _ _ _) (weight_pos μ _).le

omit [IsProbabilityMeasure μ] in
theorem cone_density (r : ℝ) (x : Γ) : Density μ (cone μ r x) := by
  refine ⟨cone_cont μ _ _,cone_nn μ _ _,?_⟩
  unfold cone
  rw [integral_div,bump_mean,div_self (weight_pos μ _).ne']

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ]
    [BorelSpace Γ] [IsTopologicalGroup Γ] in
theorem cone_zero (pr : 0 < r) (le : r ≤ dist x y) : cone μ r x y = 0 := by
  rw [cone,bump_zero pr le,zero_div]

omit [Bi Γ] [IsProbabilityMeasure μ] [IsTopologicalGroup Γ] in
theorem cone_lip (pr : 0 < r) (x y z : Γ) :
    |cone μ r x y - cone μ r x z| ≤ dist y z / r / weight μ r := by
  rw [cone,cone,←sub_div,abs_div,abs_of_pos (weight_pos μ _)]
  exact div_le_div_of_nonneg_right (bump_lip pr _ _ _) (weight_pos μ _).le


end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! A double cone is a genuine kernel. Its overlap with translates
also gives the density for the first and last random factors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

def double (r : ℝ) (x y : Γ) := ∫ z, cone μ r x z * cone μ r y z ∂μ

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ]
    [BorelSpace Γ] [IsTopologicalGroup Γ] in
theorem double_symm (r : ℝ) (x y : Γ) : double μ r x y = double μ r y x := by
  unfold double
  exact integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ]
    [BorelSpace Γ] [IsTopologicalGroup Γ] in
theorem double_zero (pr : 0 < r) (far : 2*r ≤ dist x y) : double μ r x y = 0 := by
  unfold double
  have h (z : Γ) : cone μ r x z * cone μ r y z = 0 := by
    rcases le_or_gt r (dist x z) with hz|hz
    · rw [cone_zero μ pr hz,zero_mul]
    have hi : r ≤ dist y z := by linarith only [far,hz,dist_triangle x z y,dist_comm y z]
    rw [cone_zero μ pr hi,mul_zero]
  simp only [h,integral_zero]

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ] [BorelSpace Γ]
    [IsTopologicalGroup Γ] in
theorem cone_right (r : ℝ) (x y z : Γ) : cone μ r (x*z) (y*z) = cone μ r x y := by
  simp only [cone,bump,Bi.right]

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ] [BorelSpace Γ]
    [IsTopologicalGroup Γ] in
theorem cone_left (r : ℝ) (x y z : Γ) : cone μ r (z*x) (z*y) = cone μ r x y := by
  simp only [cone,bump,Bi.left]

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ] [BorelSpace Γ]
    [IsTopologicalGroup Γ] in
theorem double_coeff (r : ℝ) (x y : Γ) :
    double μ r x y = coeff μ (cone μ r x) (cone μ r 1) y⁻¹ := by
  unfold double coeff
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have eq : cone μ r 1 (z*y⁻¹) = cone μ r y z := by
    simpa only [mul_inv_cancel] using cone_right μ r y z y⁻¹
  exact congrArg (cone μ r x z * ·) eq.symm

theorem double_density (r : ℝ) (x : Γ) : Density μ (double μ r x) := by
  have cont : Continuous (double μ r x) := by
    have eq : double μ r x = coeff μ (cone μ r x) (cone μ r 1) ∘ Inv.inv :=
      funext fun y => double_coeff μ _ _ _
    rw [eq]
    exact (continuous_coeff μ (cone_cont μ _ _) (cone_cont μ _ _)).comp continuous_inv
  refine ⟨cont,fun y => integral_nonneg fun z =>
    mul_nonneg (cone_nn μ _ _ _) (cone_nn μ _ _ _),?_⟩
  have joint : Continuous (fun p : Γ × Γ => cone μ r x p.2 * cone μ r p.1 p.2) := by
    apply ((cone_cont μ r x).comp continuous_snd).mul
    unfold cone bump
    fun_prop
  have ia := joint.integrable_of_hasCompactSupport (μ := μ.prod μ) (HasCompactSupport.of_compactSpace _)
  unfold double
  rw [integral_integral_swap ia]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (cone_density μ r x).mean
  have eq : (∫ y, cone μ r y z ∂μ) = 1 := by
    simpa only [cone_symm μ r z] using (cone_density μ r z).mean
  change (∫ y, cone μ r x z * cone μ r y z ∂μ) = cone μ r x z
  rw [integral_const_mul,eq,mul_one]


end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! A compact operator-norm ball supplies covering numbers at any
fixed relative radius. The group need not have known dimension. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular

def Ratios {Γ : Type*} [Group Γ] [MetricSpace Γ] [MeasurableSpace Γ]
    (μ : Measure Γ) :=
  ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r →
    weight μ r ≤ C * weight μ (θ*r)

variable {K : Type*} [Fintype K]

theorem covering (H : Subgroup (Turn K)) {θ : ℝ} (pt : 0 < θ) :
    ∃ n : ℕ, ∀ r : ℝ, 0 < r → ∃ a : Fin n → H,
      ∀ x : H, dist x 1 < r → ∃ i, dist (a i) x ≤ θ*r/2 := by
  obtain ⟨T,_,fin,cov⟩ := (isCompact_closedBall (0 : Endo K) 1).finite_cover_balls
    (show 0 < θ/4 by positivity)
  letI := fin.fintype
  let N := Fintype.card T
  let e : T ≃ Fin N := Fintype.equivFin _
  refine ⟨N,fun r pr => ?_⟩
  let F (x : H) := Speed.slope r x.val
  have select (i : T) : ∃ a : H, ∀ x : H, dist (F x) i.val < θ/4 →
      dist (F a) i.val < θ/4 := by
    by_cases hit : ∃ x, dist (F x) i.val < θ/4
    · obtain ⟨x,hx⟩ := hit
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨1,fun x hx => False.elim (hit ⟨x,hx⟩)⟩
  choose a ha using select
  refine ⟨a ∘ e.symm,fun x hx => ?_⟩
  have hit : F x ∈ Metric.closedBall (0 : Endo K) 1 := by
    have eq : dist x 1 = r * dist (F x) 0 := by
      have h := Speed.scale_dist pr x.val 1
      rw [show Speed.slope r (1:Turn K) = 0 by
        change r⁻¹ • ((1:Endo K)-1) = 0
        rw [sub_self,smul_zero]] at h
      exact h
    rw [eq] at hx
    exact Metric.mem_closedBall.mpr ((mul_lt_mul_iff_right₀ pr).mp (hx.trans_eq
      (mul_one r).symm)).le
  obtain ⟨p,mem,close⟩ := mem_iUnion₂.mp (cov hit)
  let i : T := ⟨p,mem⟩
  have near : dist (F x) i.val < θ/4 := close
  have bound := (dist_triangle (F (a i)) i.val (F x)).trans_lt
    (add_lt_add (ha i x near) ((dist_comm _ _).trans_lt near))
  refine ⟨e i,?_⟩
  rw [Function.comp_apply,e.symm_apply_apply]
  change dist (a i).val x.val ≤ _
  rw [Speed.scale_dist pr]
  exact (mul_le_mul_of_nonneg_left bound.le pr.le).trans_eq (by ring)

theorem ratios (H : Subgroup (Turn K)) [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H)
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] : Ratios μ := by
  intro θ pt
  obtain ⟨n,cov⟩ := covering H pt
  refine ⟨1 + 2*n,by positivity,fun r pr => ?_⟩
  obtain ⟨a,ha⟩ := cov r pr
  let F (i : Fin n) (x : H) := 2*bump (θ*r) (a i) x
  have point (x : H) : bump r 1 x ≤ ∑ i, F i x := by
    have nn (i) (_ : i ∈ Finset.univ) : 0 ≤ F i x :=
      mul_nonneg (by norm_num) (bump_nn _ _ _)
    rcases lt_or_ge (dist x 1) r with lt|le
    · obtain ⟨i,hi⟩ := ha x lt
      refine (bump_le pr _ _).trans (le_trans ?_ (Finset.single_le_sum nn (Finset.mem_univ i)))
      unfold F
      linarith only [bump_high (mul_pos pt pr) hi]
    rw [bump_zero pr (le.trans_eq (dist_comm x 1))]
    exact Finset.sum_nonneg nn
  have ia (i) (_ : i ∈ Finset.univ) : Integrable (F i) μ :=
    integ μ (continuous_const.mul (bump_cont _ _))
  have le := integral_mono (integ μ (bump_cont r (1:H))) (integrable_finset_sum _ ia) point
  rw [integral_finset_sum _ ia] at le
  simp only [F,integral_const_mul,bump_mean,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at le
  exact le.trans (by linarith only [weight_pos μ (θ*r)])


end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! Translation, inversion and isometric automorphisms preserve the
double kernel. An independent word at either end acts by translation. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

omit [Bi Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [CompactSpace Γ] [IsTopologicalGroup Γ] in
theorem double_iso {F : Γ → Γ} (iso : Isometry F) (p : MeasurePreserving F μ μ)
    (r : ℝ) (x y : Γ) : double μ r (F x) (F y) = double μ r x y := by
  let u := fun z => cone μ r (F x) z * cone μ r (F y) z
  have cu : Continuous u := (cone_cont μ _ _).mul (cone_cont μ _ _)
  have eq := integral_map (μ := μ) p.measurable.aemeasurable cu.aestronglyMeasurable
  rw [p.map_eq] at eq
  refine eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  simp only [u,cone,bump,iso.dist_eq]

omit [IsProbabilityMeasure μ] [CompactSpace Γ] in
theorem double_left (r : ℝ) (x y z : Γ) :
    double μ r (z*x) (z*y) = double μ r x y :=
  double_iso μ (isometry_iff_dist_eq.mpr (Bi.left z)) (measurePreserving_mul_left μ z) _ _ _

omit [IsProbabilityMeasure μ] in
theorem double_right (r : ℝ) (x y z : Γ) :
    double μ r (x*z) (y*z) = double μ r x y :=
  double_iso μ (isometry_iff_dist_eq.mpr (Bi.right z)) (measurePreserving_mul_right μ z) _ _ _

omit [IsProbabilityMeasure μ] in
theorem double_inv (r : ℝ) (x y : Γ) : double μ r x⁻¹ y⁻¹ = double μ r x y := by
  rw [←double_left μ r x⁻¹ y⁻¹ x,mul_inv_cancel,←double_right μ r _ _ y,one_mul,
    inv_mul_cancel_right,double_symm]

omit [IsProbabilityMeasure μ] [Bi Γ] in
theorem double_auto (F : Γ →* Γ) (iso : Isometry F) (onto : Function.Surjective F)
    (r : ℝ) (x y : Γ) : double μ r (F x) (F y) = double μ r x y :=
  double_iso μ iso (MonoidHom.measurePreserving iso.continuous onto rfl) _ _ _

omit [IsProbabilityMeasure μ] in
theorem endpoints (r : ℝ) (a b w y : Γ) :
    coeff μ (cone μ r a) (cone μ r (y*b⁻¹)) w = double μ r (a*w*b) y := by
  have h : double μ r (a*w*b) y = double μ r a (y*b⁻¹*w⁻¹) := by
    rw [←double_right μ r _ y b⁻¹,mul_inv_cancel_right,
      ←double_right μ r _ _ w⁻¹,mul_inv_cancel_right]
  rw [h]
  unfold coeff double
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have eq := cone_right μ r (y*b⁻¹) (z*w) w⁻¹
  rw [mul_inv_cancel_right] at eq
  exact congrArg (cone μ r a z * ·) eq.symm


end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! Upper and lower estimates for overlapping cones. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    (μ : Measure Γ) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

theorem double_cost (pr : 0 < r) (x y z : Γ) :
    double μ r x y - double μ r x z ≤ dist y z / r / weight μ r := by
  let d := dist y z / r / weight μ r
  have h (w : Γ) : cone μ r x w * cone μ r y w - cone μ r x w * cone μ r z w ≤
      cone μ r x w * d := by
    rw [←mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (cone_nn μ _ _ _)
    rw [cone_symm μ _ y,cone_symm μ _ z]
    exact (le_abs_self _).trans (cone_lip μ pr w y z)
  have a (t) : Integrable (fun w => cone μ r x w * cone μ r t w) μ :=
    integ μ ((cone_cont μ _ _).mul (cone_cont μ _ _))
  have b : Integrable (fun w => cone μ r x w * d) μ :=
    integ μ ((cone_cont μ _ _).mul continuous_const)
  unfold double
  rw [←integral_sub (a y) (a z)]
  apply (integral_mono ((a y).sub (a z)) b h).trans_eq
  rw [integral_mul_const,(cone_density μ _ _).mean,one_mul]

theorem double_lip (pr : 0 < r) (x y z : Γ) :
    |double μ r x y - double μ r x z| ≤ dist y z / r / weight μ r := by
  rw [abs_sub_le_iff]
  exact ⟨double_cost μ pr _ _ _,by simpa only [dist_comm z y] using double_cost μ pr x z y⟩

omit [Bi Γ] [IsProbabilityMeasure μ] [IsTopologicalGroup Γ] in
theorem at_center (pr : 0 < r) (near : dist x y ≤ r/4) (z : Γ) :
    bump (r/4) x z ≤ 4 * weight μ r ^ 2 * (cone μ r x z * cone μ r y z) := by
  have p := weight_pos μ r
  rcases le_or_gt (r/4) (dist x z) with h|h
  · rw [bump_zero (by positivity) h]
    exact mul_nonneg (by positivity) (mul_nonneg (cone_nn μ _ _ _) (cone_nn μ _ _ _))
  have close : dist y z ≤ r/2 := by
    linarith only [dist_triangle y x z,dist_comm x y,h,near]
  have one := bump_high pr (show dist x z ≤ r/2 by linarith only [pr,h])
  have two := bump_high pr close
  have prod := mul_le_mul one two (by norm_num : (0:ℝ) ≤ 1/2) (bump_nn _ _ _)
  rw [cone,cone,←mul_div_mul_comm]
  have e : 4 * weight μ r ^ 2 * (bump r x z * bump r y z /
      (weight μ r * weight μ r)) = 4 * (bump r x z * bump r y z) := by field_simp
  rw [e]
  exact (bump_le (by positivity) _ _).trans (by linarith only [prod])

theorem lower (pr : 0 < r) (near : dist x y ≤ r/4) :
    weight μ (r/4) ≤ 4 * weight μ r ^ 2 * double μ r x y := by
  have co : Continuous (fun z => cone μ r x z * cone μ r y z) :=
    (cone_cont μ _ _).mul (cone_cont μ _ _)
  have ia : Integrable (fun z => 4 * weight μ r ^ 2 * (cone μ r x z * cone μ r y z)) μ :=
    integ μ (continuous_const.mul co)
  have h := integral_mono (integ μ (bump_cont _ _)) ia (at_center μ pr near)
  rwa [bump_mean,integral_const_mul] at h


end Cone
end CutOverlaps.Dictionary.MetricCode
end

/-! At any fixed smaller relative scale, the original double cone
dominates both the narrower kernel and its rescaled slope. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Cone
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}

def Dominance (μ : Measure Γ) (θ D : ℝ) :=
  ∀ r : ℝ, 0 < r → ∀ x y : Γ, dist x y ≤ θ*r →
    1 / weight μ (θ*r) ≤ D * double μ r x y

theorem dominance (ratios : Ratios μ) (pos : 0 < θ) (small : θ ≤ 1/4) :
    ∃ D : ℝ, 0 < D ∧ Dominance μ θ D := by
  obtain ⟨A,pa,a⟩ := ratios (1/4) (by norm_num)
  obtain ⟨B,pb,b⟩ := ratios θ pos
  refine ⟨4*A*B,by positivity,fun r pr x y le => ?_⟩
  have near := le.trans ((mul_le_mul_of_nonneg_right small pr.le).trans_eq
    (show 1/4*r=r/4 by ring))
  have p := weight_pos μ r
  have q := weight_pos μ (θ*r)
  have al : weight μ r ≤ A * weight μ (r / 4) := by
    rw [←show 1/4*r = r/4 by ring]
    exact a r pr
  have prod := mul_le_mul al (b r pr) p.le (p.le.trans al)
  rw [div_le_iff₀ q]
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos p)).mp
  rw [mul_one,sq]
  apply prod.trans
  calc
    _ = A*B * weight μ (θ*r) * weight μ (r/4) := by ring
    _ ≤ A*B * weight μ (θ*r) * (4 * weight μ r ^ 2 * double μ r x y) :=
      mul_le_mul_of_nonneg_left (lower μ pr near) (by positivity)
    _ = _ := by ring

variable {D : ℝ}

theorem dominate_value (pd : 0 < D) (pos : 0 < θ) (h : Dominance μ θ D)
    (pr : 0 < r) (x y : Γ) :
    cone μ (θ*r) x y ≤ D * double μ r x y := by
  rcases le_or_gt (dist x y) (θ*r) with le|gt
  · exact (div_le_div_of_nonneg_right (bump_le (mul_pos pos pr) x y)
      (weight_pos μ _).le).trans (h r pr x y le)
  rw [cone_zero μ (mul_pos pos pr) gt.le]
  exact mul_nonneg pd.le ((double_density μ _ _).nn _)

theorem dominate_change (pd : 0 < D) (pos : 0 < θ) (h : Dominance μ θ D)
    (pr : 0 < r) (x y z : Γ) :
    cone μ (θ*r) x y - cone μ (θ*r) x z ≤
      (dist y z / r / θ) * (D * double μ r x y) := by
  have pn := mul_pos pos pr
  rcases le_or_gt (dist x y) (θ*r) with le|gt
  · apply (le_abs_self _).trans
    apply (cone_lip μ pn x y z).trans
    rw [show dist y z / (θ*r) / weight μ (θ*r) =
      dist y z / r / θ * (1 / weight μ (θ*r)) by ring]
    exact mul_le_mul_of_nonneg_left (h r pr x y le) (by positivity)
  rw [cone_zero μ pn gt.le]
  exact (sub_nonpos.mpr (cone_nn μ _ _ _)).trans
    (mul_nonneg (by positivity) (mul_nonneg pd.le ((double_density μ _ _).nn _)))


end Cone
end CutOverlaps.Dictionary.MetricCode
end
