import CutOverlaps.RotationProducts

/-! Normalize the finite posterior over each Haar point. The adjusted
law depends only on the original law and the smoothing radius. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pollen
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {u : I → ℝ} {w : I × I → ℝ} {t : Γ}

structure Tight (μ : Measure Γ) (s : ℝ) (q : I → ℝ) (p : I → Γ) : Prop where
  prob : Offer.law q
  close : ∀ y, |broad μ s q p y - 1| ≤ 1/4

def posterior (μ : Measure Γ) (s : ℝ) (q : I → ℝ) (p : I → Γ) (x : Γ) (i : I) :=
  q i * double μ s (p i) x / broad μ s q p x

def adjust (μ : Measure Γ) (s : ℝ) (q : I → ℝ) (p : I → Γ) (i : I) :=
  ∫ x, posterior μ s q p x i ∂μ

def joint (μ : Measure Γ) (s : ℝ) (q : I → ℝ) (p : I → Γ) (t : Γ) (a : I × I) :=
  ∫ x, posterior μ s q p x a.1 * posterior μ s q p (t*x) a.2 ∂μ

namespace Tight

variable (h : Tight μ s q p)
include h

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem lower (x : Γ) : 3/4 ≤ broad μ s q p x := by
  linarith only [(abs_le.mp (h.close x)).1]

omit [IsTopologicalGroup Γ] [Bi Γ] [BorelSpace Γ] [CompactSpace Γ]
    [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem pos (x : Γ) : 0 < broad μ s q p x :=
  (show (0:ℝ)<3/4 by norm_num).trans_le (h.lower x)

theorem continuous (i : I) : Continuous (fun x => posterior μ s q p x i) := by
  have c : Continuous (broad μ s q p) :=
    mean_cont q (fun j => (double_density μ s (p j)).cont)
  exact (continuous_const.mul (double_density μ s (p i)).cont).div c
    (fun x => (h.pos x).ne')

theorem post_law (x : Γ) : Offer.law (posterior μ s q p x) := by
  refine ⟨fun i => div_nonneg (mul_nonneg (h.prob.1 _) ((double_density μ _ _).nn _))
    (h.pos x).le,?_⟩
  unfold posterior
  rw [←Finset.sum_div]
  exact div_self (h.pos x).ne'

theorem law : Offer.law (adjust μ s q p) := by
  refine ⟨fun i => integral_nonneg (fun x => (h.post_law x).1 i),?_⟩
  have ia (i) (_ : i ∈ Finset.univ) := integ μ (h.continuous i)
  unfold adjust
  rw [←integral_finset_sum _ ia]
  simp only [fun x => (h.post_law x).2,integral_const,probReal_univ,one_smul]

theorem bound (i : I) : adjust μ s q p i ≤ 2 * q i := by
  have ia : Integrable (fun x => (2*q i) * double μ s (p i) x) μ :=
    integ μ (continuous_const.mul (double_density μ _ _).cont)
  refine (integral_mono (integ μ (h.continuous i)) ia ?_).trans_eq ?_
  · intro x
    change posterior μ s q p x i ≤ (2*q i) * double μ s (p i) x
    rw [posterior,div_le_iff₀ (h.pos x)]
    have nn := mul_nonneg (h.prob.1 i) ((double_density μ s (p i)).nn x)
    linarith only [nn,mul_le_mul_of_nonneg_left (h.lower x) nn]
  rw [integral_const_mul,(double_density μ _ _).mean,mul_one]

end Tight

end Pollen
end CutOverlaps.Dictionary.MetricCode
end

/-! Both finite marginals are the same adjusted law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pollen
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {u : I → ℝ} {w : I × I → ℝ} {t : Γ}

theorem fst_image (u : I × I → ℝ) (i : I) :
    Offer.image Prod.fst u i = ∑ j, u (i,j) := by
  unfold Offer.image
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp

theorem snd_image (u : I × I → ℝ) (j : I) :
    Offer.image Prod.snd u j = ∑ i, u (i,j) := by
  unfold Offer.image
  rw [Fintype.sum_prod_type]
  simp

namespace Tight
variable (h : Tight μ s q p)
include h

theorem integrable (t : Γ) (i j : I) :
    Integrable (fun x => posterior μ s q p x i * posterior μ s q p (t*x) j) μ :=
  integ μ ((h.continuous i).mul ((h.continuous j).comp
    (continuous_const.mul continuous_id)))

theorem left (t : Γ) : Offer.image Prod.fst (joint μ s q p t) = adjust μ s q p := by
  funext i
  rw [fst_image]
  unfold joint adjust
  rw [←integral_finset_sum _ (fun j _ => h.integrable t i j)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [←Finset.mul_sum,(h.post_law _).2,mul_one]

theorem right (t : Γ) : Offer.image Prod.snd (joint μ s q p t) = adjust μ s q p := by
  funext j
  rw [snd_image]
  unfold joint adjust
  rw [←integral_finset_sum _ (fun i _ => h.integrable t i j),
    ←integral_mul_left_eq_self (fun x => posterior μ s q p x j) t]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [←Finset.sum_mul,(h.post_law _).2,one_mul]

theorem joint_law (t : Γ) : Offer.law (joint μ s q p t) := by
  refine ⟨fun a => integral_nonneg fun x =>
    mul_nonneg ((h.post_law x).1 a.1) ((h.post_law (t*x)).1 a.2),?_⟩
  rw [Fintype.sum_prod_type]
  have line (i) : (∑ j, joint μ s q p t (i,j)) = adjust μ s q p i :=
    (fst_image _ _).symm.trans (congrFun (h.left t) _)
  simp only [line,h.law.2]

end Tight

end Pollen
end CutOverlaps.Dictionary.MetricCode
end

/-! A single finite law dominated by twice the original one admits,
for every translation, a coupling with uniformly small displacement. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Pollen
open Orbit Rotor CompactTurn
open InnerProductSpace
open Regular
open Offer Cone
open Sieve
variable {Γ : Type*} [Group Γ] [MetricSpace Γ] [IsTopologicalGroup Γ] [Bi Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] [CompactSpace Γ]
    {μ : Measure Γ} [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    {r s θ B : ℝ} {x y z : Γ}
variable {I : Type*} [Fintype I] {q : I → ℝ} {p : I → Γ} {f g : Γ → ℝ} {D η : ℝ}
variable {u : I → ℝ} {w : I × I → ℝ} {t : Γ}

omit [Bi Γ] [IsTopologicalGroup Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace Γ] [CompactSpace Γ] in
theorem live {i : I} (ps : 0 < s) (h : posterior μ s q p x i ≠ 0) :
    q i ≠ 0 ∧ dist (p i) x ≤ 2*s := by
  have nz := left_ne_zero_of_mul (div_ne_zero_iff.mp h).1
  refine ⟨nz,?_⟩
  by_contra! far
  exact (right_ne_zero_of_mul (div_ne_zero_iff.mp h).1) (double_zero μ ps far.le)

omit [IsTopologicalGroup Γ] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    [BorelSpace Γ] [CompactSpace Γ] in
theorem support {a : I × I} (ps : 0 < s) (h : joint μ s q p t a ≠ 0) :
    q a.1 ≠ 0 ∧ q a.2 ≠ 0 ∧ dist (t*p a.1) (p a.2) ≤ 4*s := by
  have hit : ∃ z, posterior μ s q p z a.1 * posterior μ s q p (t*z) a.2 ≠ 0 := by
    by_contra! zero
    apply h
    simp only [joint,zero,integral_zero]
  obtain ⟨z,nz⟩ := hit
  obtain ⟨a1,b1⟩ := live ps (left_ne_zero_of_mul nz)
  obtain ⟨a2,b2⟩ := live ps (right_ne_zero_of_mul nz)
  refine ⟨a1,a2,(dist_triangle _ (t*z) _).trans ?_⟩
  rw [Bi.left,dist_comm (t*z)]
  linarith only [b1,b2]

theorem couple (h : Tight μ s q p) (ps : 0 < s) :
    ∃ u : I → ℝ, Offer.law u ∧ (∀ i, u i ≤ 2*q i) ∧
      ∀ t : Γ, ∃ w : I × I → ℝ, Offer.law w ∧
        Offer.image Prod.fst w = u ∧ Offer.image Prod.snd w = u ∧
        ∀ a, w a ≠ 0 → q a.1 ≠ 0 ∧ q a.2 ≠ 0 ∧ dist (t*p a.1) (p a.2) ≤ 4*s :=
  ⟨_,h.law,h.bound,fun t => ⟨_,h.joint_law t,h.left t,h.right t,fun _ nz => support ps nz⟩⟩


end Pollen
end CutOverlaps.Dictionary.MetricCode
end
