import CutOverlaps.RotationCone
import CutOverlaps.RotationTransportLaws

/-! Integration identities for finite mixtures of continuous functions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [MetricSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] {f g : Γ → ℝ} {c r η : ℝ}
variable {I : Type*} [Fintype I] {q : I → ℝ}

omit [CompactSpace Γ] [MeasurableSpace Γ] [BorelSpace Γ] in
theorem mean_cont {u : I → Γ → ℝ} (q : I → ℝ) (cont : ∀ i, Continuous (u i)) :
    Continuous (fun z => mean q fun i => u i z) := by
  unfold mean
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (cont i)

theorem mean_integral (μ : Measure Γ) [IsProbabilityMeasure μ] {u : I → Γ → ℝ}
    (q : I → ℝ) (cont : ∀ i, Continuous (u i)) :
    (∫ z, mean q (fun i => u i z) ∂μ) = mean q (fun i => ∫ z, u i z ∂μ) := by
  have ia (i) (_ : i ∈ Finset.univ) : Integrable (fun z => q i * u i z) μ :=
    integ μ (continuous_const.mul (cont i))
  unfold mean
  rw [integral_finset_sum _ ia]
  simp only [integral_const_mul]

theorem mean_density {u : I → Γ → ℝ} (lawful : Offer.law q) (ok : ∀ i, Density μ (u i)) :
    Density μ (fun z => mean q (fun i => u i z)) := by
  have co (i) := (ok i).cont
  refine ⟨mean_cont q co,fun z => lawful.mean_nn (fun i => (ok i).nn z),?_⟩
  rw [mean_integral μ q co]
  simp only [mean,fun i => (ok i).mean,mul_one,lawful.2]

theorem mean_cost (μ : Measure Γ) [IsProbabilityMeasure μ] {u : I → Γ → ℝ}
    (q : I → ℝ) (cont : ∀ i, Continuous (u i)) (cf : Continuous f) :
    (∫ z, mean q (fun i => u i z) * f z ∂μ) = mean q (fun i => ∫ z, u i z * f z ∂μ) := by
  have co (i) : Continuous (fun z => u i z * f z) := (cont i).mul cf
  have h := mean_integral μ q co
  simpa only [mean,Finset.sum_mul,mul_assoc] using h

theorem cost_mean (μ : Measure Γ) [IsProbabilityMeasure μ] {u : I → Γ → ℝ}
    (q : I → ℝ) (cont : ∀ i, Continuous (u i)) (cf : Continuous f) :
    (∫ z, f z * mean q (fun i => u i z) ∂μ) = mean q (fun i => ∫ z, f z * u i z ∂μ) := by
  have co (i) : Continuous (fun z => f z * u i z) := cf.mul (cont i)
  have h := mean_integral μ q co
  simpa only [mean,Finset.mul_sum,mul_left_comm] using h

theorem difference (q : I → ℝ) (a b : I → ℝ) :
    mean q a - mean q b = mean q (fun i => a i - b i) := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

theorem estimate {u : I → Γ → ℝ} (lawful : Offer.law q)
    (cont : ∀ i, Continuous (u i)) (cf : Continuous f) (a : I → ℝ)
    (bound : ∀ i, a i - (∫ z, u i z * f z ∂μ) ≤ η) :
    mean q a - (∫ z, mean q (fun i => u i z) * f z ∂μ) ≤ η := by
  rw [mean_cost μ q cont cf,difference]
  exact lawful.mean_le (fun i _ => bound i)


end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! The one-label hypothesis bounds a single double smoothing, with
the fixed ceiling 5/2. No regularity of the atomic law is assumed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

def narrow (μ : Measure Γ) (s : ℝ) (q : I → ℝ) (p : I → Γ) (x : Γ) :=
  mean q (fun i => cone μ s (p i) x)

def broad (μ : Measure Γ) (r : ℝ) (q : I → ℝ) (p : I → Γ) (x : Γ) :=
  mean q (fun i => double μ r (p i) x)

structure Spread (μ : Measure Γ) (r : ℝ) (q : I → ℝ) (p : I → Γ) : Prop where
  prob : Offer.law q
  high : ∀ x, broad μ r q p x ≤ 5/2

namespace Spread

variable (h : Spread μ r q p)
include h

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem transport {F : Γ → Γ} (onto : Function.Surjective F)
    (pres : ∀ x y, double μ r (F x) (F y) = double μ r x y) :
    Spread μ r q (F ∘ p) := by
  refine ⟨h.prob,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := onto y
  simpa only [broad,Function.comp_apply,pres] using h.high x

omit [IsProbabilityMeasure μ] [CompactSpace Γ] in
theorem pre (a : Γ) : Spread μ r q (fun i => a*p i) :=
  h.transport (F := fun x => a*x) (fun y => ⟨a⁻¹*y,mul_inv_cancel_left _ _⟩)
    (fun x y => double_left _ _ x y _)

omit [IsProbabilityMeasure μ] in
theorem post (a : Γ) : Spread μ r q (fun i => p i*a) :=
  h.transport (F := fun x => x*a) (fun y => ⟨y*a⁻¹,inv_mul_cancel_right _ _⟩)
    (fun x y => double_right _ _ x y _)

omit [IsProbabilityMeasure μ] in
theorem inverse : Spread μ r q (fun i => (p i)⁻¹) :=
  h.transport (F := Inv.inv) inv_surjective (double_inv _ _)

omit [IsProbabilityMeasure μ] [Bi Γ] in
theorem turn (F : Γ →* Γ) (iso : Isometry F) (onto : Function.Surjective F) :
    Spread μ r q (F ∘ p) :=
  h.transport onto (double_auto _ _ iso onto _)

theorem wide : Density μ (broad μ r q p) :=
  mean_density h.prob fun _ => double_density _ _ _

theorem thin (s : ℝ) : Density μ (narrow μ s q p) :=
  mean_density h.prob fun _ => cone_density _ _ _

end Spread

end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! Every narrower cone average has bounded height and bounded
scale-normalized Lipschitz constant. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

structure Test (μ : Measure Γ) (B r : ℝ) (f : Γ → ℝ) : Prop where
  prob : Density μ f
  upper : ∀ x, f x ≤ B
  vary : ∀ x y, f x - f y ≤ B * (dist x y / r)

def price (D θ : ℝ) := 5/2 * (D + D/θ)

theorem price_pos (pd : 0 < D) (pt : 0 < θ) : 0 < price D θ := by
  unfold price
  positivity

theorem Spread.small (h : Spread μ r q p) (pr : 0 < r)
    (pd : 0 < D) (pt : 0 < θ) (dominates : Dominance μ θ D) :
    Test μ (price D θ) r (narrow μ (θ*r) q p) := by
  refine ⟨h.thin _,?_,?_⟩
  · intro x
    calc
      _ ≤ D * broad μ r q p x := by
        unfold broad narrow mean
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_left_comm D]
        exact mul_le_mul_of_nonneg_left (dominate_value pd pt dominates pr _ _) (h.prob.1 i)
      _ ≤ D * (5/2) := mul_le_mul_of_nonneg_left (h.high _) pd.le
      _ ≤ price D θ := by
        unfold price
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)
  intro x y
  calc
    _ ≤ (dist x y / r / θ) * (D * broad μ r q p x) := by
      unfold narrow broad
      rw [difference]
      unfold mean
      rw [Finset.mul_sum,Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_left_comm D (q i),mul_left_comm _ (q i)]
      exact mul_le_mul_of_nonneg_left (dominate_change pd pt dominates pr _ _ _) (h.prob.1 i)
    _ ≤ (dist x y / r / θ) * (D * (5/2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h.high _) pd.le) (by positivity)
    _ = 5/2 * (D/θ) * (dist x y / r) := by ring
    _ ≤ price D θ * (dist x y / r) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left pd.le) (by norm_num)) (by positivity)


end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! Scale-controlled tests are stable under right translation averages
and under correlation with a probability density. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

def act (q : I → ℝ) (p : I → Γ) (f : Γ → ℝ) (x : Γ) :=
  mean q (fun i => f (x*p i))

namespace Test
variable (hf : Test μ B r f)
include hf

omit [Bi Γ] [μ.IsHaarMeasure] [IsTopologicalGroup Γ] [BorelSpace Γ]
    [IsProbabilityMeasure μ] [CompactSpace Γ] [Group Γ] in
theorem abs (x : Γ) : |f x| ≤ B := (abs_of_nonneg (hf.prob.nn x)).trans_le (hf.upper _)

theorem act_test (lawful : Offer.law q) (p : I → Γ) : Test μ B r (act q p f) := by
  have a (i) : Density μ (fun z => f (z*p i)) :=
    ⟨hf.prob.cont.comp (continuous_id.mul continuous_const),fun z => hf.prob.nn _,
      (integral_mul_right_eq_self f _).trans hf.prob.mean⟩
  refine ⟨mean_density lawful a,fun x => lawful.mean_le (fun i _ => hf.upper _),?_⟩
  intro x y
  unfold act
  rw [difference]
  refine lawful.mean_le fun i _ => ?_
  simpa only [Bi.right] using hf.vary (x*p i) (y*p i)

theorem correlate (hg : Density μ g) : Test μ B r (coeff μ g f) := by
  have ia (x : Γ) : Integrable (fun z => g z * f (z*x)) μ :=
    integ μ (hg.cont.mul (hf.prob.cont.comp (continuous_id.mul continuous_const)))
  refine ⟨hg.coefficient hf.prob,?_,?_⟩
  · intro x
    have ib : Integrable (fun z => g z * B) μ := integ μ (hg.cont.mul continuous_const)
    refine (integral_mono (ia x) ib (fun z =>
      mul_le_mul_of_nonneg_left (hf.upper _) (hg.nn z))).trans_eq ?_
    rw [integral_mul_const,hg.mean,one_mul]
  intro x y
  let d := B * (dist x y / r)
  have ib : Integrable (fun z => g z * d) μ := integ μ (hg.cont.mul continuous_const)
  unfold coeff
  rw [←integral_sub (ia x) (ia y)]
  refine (integral_mono ((ia x).sub (ia y)) ib ?_).trans_eq ?_
  · intro z
    change g z * f (z*x) - g z * f (z*y) ≤ g z * d
    rw [←mul_sub]
    refine mul_le_mul_of_nonneg_left ?_ (hg.nn _)
    simpa only [d,Bi.left] using hf.vary (z*x) (z*y)
  rw [integral_mul_const,hg.mean,one_mul]

end Test

omit [Bi Γ] [μ.IsHaarMeasure] in
theorem action_mean (μ : Measure Γ) [IsProbabilityMeasure μ]
    (q : I → ℝ) (p : I → Γ) (cf : Continuous f) (cg : Continuous g) :
    (∫ z, f z * act q p g z ∂μ) = mean q (fun i => coeff μ f g (p i)) := by
  have co (i) : Continuous (fun z => g (z*p i)) :=
    cg.comp (continuous_id.mul continuous_const)
  exact cost_mean μ q co cf


end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! Replace atomic evaluation of a Lipschitz test by a narrow smoothing
at a uniformly controlled loss. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

theorem local_loss (pr : 0 < r) (pt : 0 < θ) (pn : 0 ≤ B)
    (cf : Continuous f) (var : ∀ x y, f x - f y ≤ B * (dist x y / r)) (x : Γ) :
    f x - (∫ z, cone μ (θ*r) x z * f z ∂μ) ≤ B*θ := by
  let k := cone μ (θ*r) x
  have hk : Density μ k := cone_density μ _ _
  have ia : Integrable (fun z => k z * (f x - B*θ)) μ :=
    integ μ (hk.cont.mul continuous_const)
  have ib : Integrable (fun z => k z * f z) μ := integ μ (hk.cont.mul cf)
  have bound : (∫ z, k z * (f x - B*θ) ∂μ) ≤ ∫ z, k z * f z ∂μ := by
    refine integral_mono ia ib fun z => ?_
    rcases le_or_gt (θ*r) (dist x z) with far|near
    · have zero : k z = 0 := cone_zero μ (mul_pos pt pr) far
      change k z * _ ≤ k z * _
      rw [zero,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (hk.nn z)
    have cmp := (var x z).trans (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ pr).mpr near.le) pn)
    linarith only [cmp]
  rw [integral_mul_const,hk.mean,one_mul] at bound
  exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp bound)

omit [Bi Γ] [μ.IsHaarMeasure] [IsTopologicalGroup Γ] [Group Γ] in
theorem small_pairing (cf : Continuous f) (cg : Continuous g)
    (bound : ∀ x, |g x| ≤ D) (pd : 0 < D) (pe : 0 < η)
    (low : (∫ z, f z ^ 2 ∂μ) ≤ (η/D)^2) :
    (∫ z, g z * f z ∂μ) ≤ η := by
  have high : (∫ z, g z ^ 2 ∂μ) ≤ D^2 := by
    rw [←norm_sq μ cg]
    exact pow_le_pow_left₀ (norm_nonneg _) (vec_bound μ cg pd bound) 2
  have h := (cauchy μ cg cf).trans
    (mul_le_mul high low (integral_nonneg (fun z => sq_nonneg _)) (sq_nonneg _))
  rw [←mul_pow,mul_div_cancel₀ _ pd.ne'] at h
  exact le_of_sq_le_sq h pe.le

theorem narrow_loss (h : Spread μ r q p) (pr : 0 < r)
    (pt : 0 < θ) (pn : 0 ≤ B) (cf : Continuous f)
    (var : ∀ x y, f x - f y ≤ B * (dist x y / r)) :
    mean q (fun i => f (p i)) - (∫ z, narrow μ (θ*r) q p z * f z ∂μ) ≤ B*θ :=
  estimate h.prob (fun i => cone_cont μ (θ*r) (p i)) cf _
    (fun i => local_loss pr pt pn cf var (p i))


end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! Once the target relative scale and the error are fixed, all
sufficiently fine radii have a common coefficient estimate. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

structure Input (μ : Measure Γ) : Prop where
  ratios : Ratios μ
  speeds : ∀ m, ∃ L, 0 < L ∧ Covar.Speeds Γ m L

def diff (t : Γ) (f : Γ → ℝ) (x : Γ) := f x - f (t*x)

def Stable (μ : Measure Γ) (B η r : ℝ) :=
  0 < r ∧ 0 < B ∧ 0 < η ∧ ∃ θ D : ℝ, 0 < θ ∧ 0 < D ∧
    2*B*θ ≤ η/2 ∧ Dominance μ θ D ∧
    ∀ t : Γ, dist t 1 ≤ 2*r → ∀ f g : Γ → ℝ, Test μ B r f → Test μ B r g →
      (∫ z, diff t (coeff μ f g) z ^ 2 ∂μ) ≤ (η/2 / price D θ)^2

theorem stable (input : Input μ) (pb : 0 < B) (pe : 0 < η) :
    ∃ s : ℝ, 0 < s ∧ ∀ r, 0 < r → r ≤ s → Stable μ B η r := by
  let θ := min (1/4) (η/(4*B))
  have pt : 0 < θ := by unfold θ; positivity
  have small : 2*B*θ ≤ η/2 := by
    have le := (le_div_iff₀ (show 0 < 4*B by positivity)).mp (min_le_right (1/4) (η/(4*B)))
    unfold θ
    linarith only [le]
  obtain ⟨D,pd,h⟩ := dominance input.ratios pt (min_le_left _ _)
  have pc := price_pos pd pt
  obtain ⟨a,pa,ok⟩ := Regular.modulus μ input.speeds pb
    (show 0 < (η/2 / price D θ)^2 by positivity)
  refine ⟨a/2,by positivity,fun r pr le => ⟨pr,pb,pe,θ,D,pt,pd,small,h,?_⟩⟩
  intro t near f g hf hg
  have d : dist t⁻¹ 1 ≤ a := by rw [inv_one_dist];linarith only [near,le]
  have e := ok _ d f g hf.prob.cont hg.prob.cont hf.abs hg.abs
  have eq (z) : diff t (coeff μ f g) z ^ 2 =
      (coeff μ f g (t*z) - coeff μ f g z)^2 := by unfold diff;ring
  simpa only [eq,inv_inv] using e

omit [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [CompactSpace Γ] [BorelSpace Γ]
    [IsTopologicalGroup Γ] in
theorem Test.diff_bound (h : Test μ B r f) (t x y : Γ) :
    diff t f x - diff t f y ≤ 2*B*(dist x y / r) := by
  have a := h.vary x y
  have b := h.vary (t*y) (t*x)
  rw [Bi.left,dist_comm y x] at b
  unfold diff
  linarith only [a,b]


end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! A broad smoothing may replace each middle factor when tested
between two bounded endpoint functions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

theorem shift_loss (st : Stable μ B η r) (h : Spread μ r q p)
    (hf : Test μ B r f) (hg : Test μ B r g) (t : Γ) (near : dist t 1 ≤ 2*r) :
    mean q (fun i => diff t (coeff μ f g) (p i)) ≤ η := by
  obtain ⟨pr,pb,pe,θ,D,pt,pd,small,dom,ok⟩ := st
  have ht := hg.correlate hf.prob
  have co : Continuous (diff t (coeff μ f g)) :=
    ht.prob.cont.sub (ht.prob.cont.comp (continuous_const.mul continuous_id))
  have a := narrow_loss h pr pt (show 0 ≤ 2*B by positivity) co (ht.diff_bound t)
  have u := h.small pr pd pt dom
  have b := small_pairing co u.prob.cont u.abs (price_pos pd pt) (half_pos pe)
    (ok t near f g hf hg)
  linarith only [a,b,small]

theorem broad_average (q : I → ℝ) (p : I → Γ) (cf : Continuous f) :
    (∫ z, broad μ r q p z * f z ∂μ) =
      ∫ t, double μ r 1 t * mean q (fun i => f (t*p i)) ∂μ := by
  have c (i) : Continuous (fun t => f (t*p i)) :=
    cf.comp (continuous_id.mul continuous_const)
  unfold broad
  rw [mean_cost μ q (fun i => (double_density μ r (p i)).cont) cf,
    cost_mean μ q c (double_density μ r 1).cont]
  apply congrArg (mean q)
  funext i
  rw [←integral_mul_right_eq_self (fun z => double μ r (p i) z * f z) (p i)]
  have eq (t) : double μ r (p i) (t*p i) = double μ r 1 t := by
    simpa only [one_mul] using double_right μ r 1 t (p i)
  simp only [eq]

theorem compare (st : Stable μ B η r) (h : Spread μ r q p)
    (hf : Test μ B r f) (hg : Test μ B r g) :
    mean q (fun i => coeff μ f g (p i)) - (∫ z, broad μ r q p z * coeff μ f g z ∂μ) ≤ η := by
  let F := coeff μ f g
  let a := mean q (fun i => F (p i))
  let b (t) := mean q (fun i => F (t*p i))
  let k := double μ r 1
  have ck : Density μ k := double_density μ _ _
  have cf : Continuous F := continuous_coeff μ hf.prob.cont hg.prob.cont
  have cb : Continuous b := mean_cont q (u := fun i t => F (t*p i))
    (fun _ => cf.comp (continuous_id.mul continuous_const))
  have lo (t : Γ) : k t * (a - η) ≤ k t * b t := by
    rcases le_or_gt (dist t 1) (2*r) with le|gt
    · have hi := shift_loss st h hf hg t le
      have d : a - b t ≤ η := by unfold a b;rw [difference];exact hi
      exact mul_le_mul_of_nonneg_left (by linarith only [d]) (ck.nn t)
    have zero : k t = 0 := double_zero μ st.1 (gt.le.trans_eq (dist_comm _ _))
    rw [zero,zero_mul,zero_mul]
  have le := integral_mono (integ μ (ck.cont.mul continuous_const))
    (integ μ (ck.cont.mul cb)) lo
  simp only [Pi.mul_apply,integral_mul_const,ck.mean,one_mul] at le
  rw [broad_average q p cf]
  change a - (∫ t, k t * b t ∂μ) ≤ η
  linarith only [le]


end Sieve
end CutOverlaps.Dictionary.MetricCode
end

/-! The first good middle factor caps the variance independently of
the relative scale. Later factors contract it, up to an additive loss. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Sieve
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}

theorem price_bound (st : Stable μ B η r) (h : Spread μ r q p)
    (hg : Test μ B r g) :
    variance μ (act q p g) ≤
      (∫ z, broad μ r q p z * coeff μ (act q p g) g z ∂μ) - 1 + η := by
  have hf := hg.act_test h.prob p
  rw [hf.prob.var_eq,action_mean μ q p hf.prob.cont hg.prob.cont]
  linarith only [compare st h hf hg]

theorem initial (st : Stable μ B η r) (h : Spread μ r q p)
    (hg : Test μ B r g) : variance μ (act q p g) ≤ 3/2 + η := by
  have hf := hg.act_test h.prob p
  let F := coeff μ (act q p g) g
  have ok : Density μ F := hf.prob.coefficient hg.prob
  have hi : (∫ z, broad μ r q p z * F z ∂μ) ≤ 5/2 := by
    have ia : Integrable (fun z => broad μ r q p z * F z) μ :=
      integ μ (h.wide.cont.mul ok.cont)
    have ib : Integrable (fun z => (5/2) * F z) μ := integ μ (continuous_const.mul ok.cont)
    apply (integral_mono ia ib (fun z => mul_le_mul_of_nonneg_right (h.high z) (ok.nn z))).trans_eq
    rw [integral_const_mul,ok.mean,mul_one]
  apply (price_bound st h hg).trans
  change (∫ z, broad μ r q p z * F z ∂μ) - 1 + η ≤ _
  linarith only [hi]

theorem improve [PreconnectedSpace Γ] (st : Stable μ B η r) (h : Spread μ r q p)
    (hg : Test μ B r g) :
    variance μ (act q p g) ≤ 3/4 * variance μ g + 2*η := by
  have hf := hg.act_test h.prob p
  linarith only [price_bound st h hg,hf.prob.contract hg.prob h.wide h.high]


end Sieve
end CutOverlaps.Dictionary.MetricCode
end
