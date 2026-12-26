import CutOverlaps.ComparisonBrackets
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! A first-order approximation by contractions suffices to recover the exponential by discrete powers. This form does not require a logarithm chart. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

open NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

theorem exponential_direction (x : B) {r : ℕ → ℝ} (p : ∀ i, 0 < r i)
    (s : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun i => (r i)⁻¹ • (exp (r i • x) - 1)) atTop (𝓝 x) := by
  have d := hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_exp_smul_const x (0:ℝ))
  simp only [zero_add,zero_smul,exp_zero,one_mul] at d
  exact d.comp (tendsto_nhdsWithin_iff.mpr ⟨s,Eventually.of_forall fun i => (p i).ne'⟩)

omit [NormedAlgebra ℝ B] [CompleteSpace B] in
theorem telescope {a b : B} (h : ‖a‖ ≤ 1) {C : ℝ}
    (n : ℕ) (k : ∀ j ≤ n, ‖b^j‖ ≤ C) :
    ‖a^n - b^n‖ ≤ n * ‖a-b‖ * C := by
  induction n with
  | zero => simp
  | succ n ih =>
    have eq : a^(n+1) - b^(n+1) = a * (a^n-b^n) + (a-b)*b^n := by
      rw [pow_succ',pow_succ',mul_sub,sub_mul,sub_add_sub_cancel]
    rw [eq]
    have left := (norm_mul_le a (a^n-b^n)).trans
      (mul_le_of_le_one_left (norm_nonneg _) h)
    have right := (norm_mul_le (a-b) (b^n)).trans
      (mul_le_mul_of_nonneg_left (k n n.le_succ) (norm_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add
      (left.trans (ih fun i hi => k i (hi.trans n.le_succ))) right).trans_eq ?_)
    rw [Nat.cast_succ,add_mul,one_mul,add_mul]

def slice (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem slice_pos (n : ℕ) : 0 < slice n := by unfold slice; positivity

theorem finite_power (x : B) (n j : ℕ) :
    (exp (slice n • x))^j = exp (((j:ℝ) * slice n) • x) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ B
  rw [←exp_nsmul,←Nat.cast_smul_eq_nsmul ℝ,smul_smul]

theorem last_time (n : ℕ) : ((n+1:ℕ) : ℝ) * slice n = 1 := by
  rw [slice,Nat.cast_succ,one_div,mul_inv_cancel₀ (by positivity)]

theorem approximate (x : B) {u : ℕ → B} (h : ∀ i, ‖u i‖ ≤ 1)
    (d : Tendsto (fun n => (slice n)⁻¹ • (u n - 1)) atTop (𝓝 x)) :
    Tendsto (fun n => (u n)^(n+1)) atTop (𝓝 (exp x)) := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ B
  have s : Tendsto slice atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have small := (d.sub (exponential_direction x slice_pos s)).norm
  rw [sub_self,norm_zero] at small
  have c : Continuous (fun t : ℝ => exp (t • x)) :=
    exp_continuous.comp (continuous_id.smul continuous_const)
  obtain ⟨C,b⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn c.continuousOn
  rw [tendsto_iff_dist_tendsto_zero]
  have lim := small.mul_const C
  rw [zero_mul] at lim
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim
  have bound (j : ℕ) (hj : j ≤ n+1) : ‖exp (slice n • x)^j‖ ≤ C := by
    rw [finite_power]
    exact b _ ⟨mul_nonneg (Nat.cast_nonneg j) (slice_pos n).le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (slice_pos n).le).trans_eq (last_time n)⟩
  have cmp := telescope (h n) (n+1) bound
  rw [finite_power,last_time,one_smul] at cmp
  rw [dist_eq_norm,←smul_sub,sub_sub_sub_cancel_right,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr (slice_pos n)).le]
  have time : (slice n)⁻¹ = ((n+1:ℕ):ℝ) := by rw [slice,one_div,inv_inv,Nat.cast_succ]
  rw [time]
  exact cmp

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Classical identification of the matrix Lie algebra. The space used for the ball estimates consists exactly of generators of one-parameter subgroups. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

open NormedSpace

theorem matrix_power (U : Turn K) (n : ℕ) :
    Rotor.matrix (U^n) = (Rotor.matrix U)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ,pow_succ,←ih]
    rfl

theorem exponential_member [CompactSpace G] (h : X ∈ Gauge.tangent G) :
    exp X ∈ Rotor.matrix '' (G : Set (Turn K)) := by
  have closed : IsClosed (Rotor.matrix '' (G : Set (Turn K))) :=
    ((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace G)).image
      (matrix_isometry (K:=K)).continuous).isClosed
  obtain ⟨u,k⟩ := h slice slice_pos tendsto_one_div_add_atTop_nhds_zero_nat
  have a := approximate X (fun i => matrix_norm (u i).val) k.dir
  apply closed.mem_of_tendsto a
  filter_upwards with n
  exact ⟨(u n).val ^ (n+1),G.pow_mem (u n).property _,matrix_power _ _⟩

theorem exponential_criterion [CompactSpace G] :
    X ∈ Gauge.tangent G ↔
      ∀ t : ℝ, exp (t • X) ∈ Rotor.matrix '' (G : Set (Turn K)) := by
  constructor
  · exact fun h t => exponential_member ((Gauge.tangent G).smul_mem t h)
  intro h r p l
  choose v mem eq using fun i => h (r i)
  refine ⟨fun i => ⟨v i,mem i⟩,?_,?_⟩
  · have c : Continuous (fun t : ℝ => exp (t • X)) :=
      continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_const X t).continuousAt
    have a : Tendsto (fun i => Rotor.matrix (v i)) atTop (𝓝 (1:Endo K)) := by
      have b := (c.tendsto 0).comp l
      rw [show (0:ℝ) • X = 0 from zero_smul ℝ X,exp_zero] at b
      exact b.congr (fun i => (eq i).symm)
    have e := tendsto_iff_dist_tendsto_zero.mp a
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact e
  · refine (exponential_direction X p l).congr ?_
    intro i
    change _ = Speed.slope (r i) (v i)
    rw [Speed.slope,eq i]

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Project the exponential onto the same velocity space as in the small-ball proof. Its derivative there is the identity, so the exponential covers an actual group neighbourhood. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

open NormedSpace
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 600000

def projected (G : Subgroup (Turn K)) (x : Gauge.tangent G) : Gauge.tangent G :=
  Gauge.project G (exp x.val - 1)

private theorem open_projection {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (i : V →L[ℝ] B) (p : B →L[ℝ] V) (fix : ∀ x, p (i x) = x) :
    let f := fun x => p (exp (i x) - 1)
    HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) 0 ∧
      Filter.map f (𝓝 0) = 𝓝 0 := by
  letI : CompleteSpace V := FiniteDimensional.complete ℝ V
  let L : B →L[ℝ] B := 1
  have a : HasStrictFDerivAt exp L (i 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero (𝕂:=ℝ) (𝔸:=B)
  have b := (a.comp 0 i.hasStrictFDerivAt).sub_const (1:B)
  have c := p.hasStrictFDerivAt.comp 0 b
  have ident : p.comp (L.comp i) = (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) :=
    ContinuousLinearMap.ext fix
  rw [ident] at c
  refine ⟨c,?_⟩
  have e := HasStrictFDerivAt.map_nhds_eq_of_equiv (f':=ContinuousLinearEquiv.refl ℝ V) c
  simpa only [map_zero,exp_zero,sub_self] using e

theorem regular (G : Subgroup (Turn K)) :
    HasStrictFDerivAt (projected G)
      (ContinuousLinearEquiv.refl ℝ (Gauge.tangent G) : _ →L[ℝ] _) 0 ∧
    Filter.map (projected G) (𝓝 0) = 𝓝 0 :=
  open_projection (V:=Gauge.tangent G) (B:=Endo K)
    (Gauge.tangent G).subtypeL (Gauge.project G) Gauge.fixed

theorem open_at_zero (G : Subgroup (Turn K)) :
    Filter.map (projected G) (𝓝 0) = 𝓝 0 := (regular G).2

theorem logarithms (G : Subgroup (Turn K)) [CompactSpace G] {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ u : G in 𝓝 1, ∃ X ∈ Gauge.tangent G, ‖X‖ < δ ∧ exp X = Rotor.matrix u.val := by
  obtain ⟨b,pb,lower⟩ := Gauge.local_lower G
  let V := Gauge.tangent G
  let S := {x : V | ‖x.val‖ < δ ∧ dist (exp x.val) 1 < b}
  have good : S ∈ 𝓝 (0:V) := by
    letI := NormedAlgebra.restrictScalars ℚ ℝ (Endo K)
    have co : Continuous (fun x : V => ‖x.val‖) := continuous_subtype_val.norm
    have ce : Continuous (fun x : V => dist (exp x.val) 1) :=
      (exp_continuous.comp continuous_subtype_val).dist continuous_const
    refine inter_mem (co.continuousAt.eventually (gt_mem_nhds ?_))
      (ce.continuousAt.eventually (gt_mem_nhds ?_))
    · simpa using p
    · simpa using pb
  have image : projected G '' S ∈ 𝓝 0 := (open_at_zero G) ▸ image_mem_map good
  have cont : Tendsto (@Gauge.coord K _ G) (𝓝 1) (𝓝 0) := by
    simpa only [Gauge.origin] using (Gauge.continuous G).tendsto (1:G)
  filter_upwards [cont image,closedBall_mem_nhds (1:G) pb] with u got near
  obtain ⟨x,⟨tiny,small⟩,eq⟩ := got
  obtain ⟨U,mem,same⟩ := exponential_member x.property
  let v : G := ⟨U,mem⟩
  have vn : v ∈ closedBall (1:G) b := by
    rw [mem_closedBall]
    change dist (Rotor.matrix U) (1:Endo K) ≤ _
    rw [same]
    exact small.le
  have e : Gauge.coord v = Gauge.coord u := by
    rw [←eq]
    change Gauge.project G (Rotor.matrix U - 1) = _
    rw [same]
    rfl
  have equal : v = u := by
    have bound := lower _ vn _ near
    rw [e,dist_self,mul_zero] at bound
    exact dist_eq_zero.mp (le_antisymm bound dist_nonneg)
  refine ⟨x.val,x.property,tiny,?_⟩
  rw [←equal]
  exact same.symm

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end

/-! Short exponentials from the tangent space generate the full identity component algebraically. -/

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace NNReal
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
namespace Infinitesimal
open Orbit Rotor Speed CompactTurn Gauge

variable {K : Type*} [Fintype K] {G H : Subgroup (Turn K)} {X Y Z : Endo K}

open NormedSpace

/-- Arbitrarily short exponentials generate the entire identity component.
The closure on the left is algebraic. -/
theorem generated (G : Subgroup (Turn K)) [CompactSpace G] {δ : ℝ} (p : 0 < δ) :
    Subgroup.closure {U : Turn K | ∃ X ∈ Gauge.tangent G, ‖X‖ < δ ∧
      exp X = Rotor.matrix U} = component G := by
  let S := {U : Turn K | ∃ X ∈ Gauge.tangent G, ‖X‖ < δ ∧ exp X = Rotor.matrix U}
  let L := Subgroup.closure S
  haveI : CompactSpace (component G) :=
    isCompact_iff_compactSpace.mp (compact_component G)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro U ⟨X,h,_,eq⟩
    rw [← Infinitesimal.component_eq G] at h
    obtain ⟨V,k,m⟩ := exponential_member h
    exact (Rotor.matrix_injective (m.trans eq)) ▸ k
  obtain ⟨r,pr,small⟩ := Metric.eventually_nhds_iff.mp (logarithms G p)
  intro U h
  let P := fun W : Turn K => W ∈ L
  have eq : P U = P 1 := by
    refine Center.local_global (CompactTurn.connected G) P pr ?_ h
    intro V v t W _
    have mem : V ∈ L := Subgroup.subset_closure
      (small (y:=⟨V,CompactTurn.within G v⟩) t)
    exact propext (Subgroup.mul_mem_cancel_right L mem)
  exact eq.mpr L.one_mem

end Infinitesimal
end CutOverlaps.Dictionary.MetricCode
end
