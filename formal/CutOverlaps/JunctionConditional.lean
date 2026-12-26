import CutOverlaps.JunctionWindows
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Pi

/-! The entropy rate of the actual natural label on every invariant
quotient equals the word-point mutual information rate. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem precision_large : Tendsto (S.precision p) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const d.positive_chi

omit [Nonempty A] [BorelSpace E] in
theorem fee_limit (R : ℝ) :
    Tendsto (fun n => S.fee p p.μ R n / n) atTop (𝓝 0) := by
  have c := (tendsto_const_nhds (x := Mesh.overhead E (R+Mesh.width E))).div_atTop
    tendsto_natCast_atTop_atTop
  have l := c.add (d.deviation_limit.const_mul (Module.finrank ℝ E : ℝ))
  rw [mul_zero,add_zero] at l
  apply l.congr'
  filter_upwards with n
  rw [Similarities.fee,add_div,mul_div_assoc]

theorem natural_grid (v : S.stable p V) :
    Tendsto (fun n => Mesh.H ((S.measure p).map (proj V)) (S.precision p n) / n)
      atTop (𝓝 (Trip.chi p S.ρ * S.D p V)) := by
  have h := ((d.grid_rate v).comp d.precision_large).const_mul (Trip.chi p S.ρ)
  apply h.congr'
  filter_upwards with n
  change _ * (_ / (n * Trip.chi p S.ρ)) = _
  rw [←div_div,mul_div_cancel₀ _ d.positive_chi.ne']

theorem natural (v : S.stable p V) :
    Tendsto (fun n => S.label_cost p.μ V n / n)
      atTop (𝓝 (Trip.chi p S.ρ * S.D p V)) := by
  obtain ⟨R,r,h⟩ := d.bounded
  have low := (d.natural_grid v).sub (d.fee_limit R)
  have high := (d.scalar_limit.add (d.natural_grid v)).add (d.fee_limit R)
  rw [sub_zero] at low
  rw [zero_add,add_zero] at high
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low high (fun n => ?_) (fun n => ?_)
  · rw [←sub_div]
    exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr
      (map_of_label r.le h (WordInfo.finite d.paid n) (d.deviation_integrable n) V))
      (Nat.cast_nonneg _)
  have a := label_of_grid r.le h (d.scalar_finite n)
    (d.grid_finite V (S.precision p n)) (d.deviation_integrable n)
  rw [path_grid] at a
  rw [←add_div,←add_div]
  exact div_le_div_of_nonneg_right a (Nat.cast_nonneg _)

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Record one boundary bit on each original letter, with the first
letter of each block distinguished. The list of grouped letters can
then be reconstructed without any prefix-code assumption. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {N : ℕ}
open Report

namespace WordCode

variable (c : WordCode p S N)

def showWord : List (Fin N) → List (Fin N × Bool)
  | [] => []
  | a :: w => (a,true) :: w.map (fun i => (i,false))

def encode (w : List A) := w.flatMap (fun a => showWord (c.word a))

def unpack : List (Fin N × Bool) → List (Fin N) × List (List (Fin N))
  | [] => ([],[])
  | (i,false) :: v => (i :: (unpack v).1,(unpack v).2)
  | (i,true) :: v => ([],(i :: (unpack v).1) :: (unpack v).2)

theorem unpack_tail (w : List (Fin N)) (v : List (Fin N × Bool)) :
    unpack (w.map (fun i => (i,false)) ++ v) = (w ++ (unpack v).1,(unpack v).2) := by
  induction w with
  | nil => simp
  | cons a w ih => simp [unpack,ih]

theorem recover (w : List A) : unpack (c.encode w) = ([],w.map c.word) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change unpack (showWord (c.word a) ++ c.encode w) = _
    have h := c.long a
    cases e : c.word a with
    | nil => rw [e] at h; exact False.elim (lt_irrefl _ h)
    | cons i u => simp [showWord,unpack,unpack_tail,ih,e]

theorem injective_encode : Function.Injective c.encode := by
  intro w v e
  have z := congrArg unpack e
  rw [c.recover,c.recover] at z
  exact List.map_injective_iff.mpr c.injective ((Prod.mk.inj z).2)

theorem encode_length (w : List A) : (c.encode w).length = (c.serial w).length := by
  have a (v : List (Fin N)) : (showWord v).length = v.length := by
    cases v <;> simp [showWord]
  induction w with
  | nil => rfl
  | cons i w ih =>
    change (showWord (c.word i) ++ c.encode w).length = (c.word i ++ c.serial w).length
    rw [List.length_append,List.length_append,ih,a]

def menuWords (N n : ℕ) : Finset (List (Fin N × Bool)) :=
  Finset.univ.image (List.ofFn (n := n))

theorem menuWords_mem (w : List (Fin N × Bool)) : w ∈ menuWords N w.length :=
  Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,List.ofFn_get w⟩

theorem menuWords_nonempty (u : 0 < N) (k : ℕ) : (menuWords N k).Nonempty := by
  letI : Nonempty (Fin N) := ⟨⟨0,u⟩⟩
  exact Finset.univ_nonempty.image _

theorem menuWords_card (N k : ℕ) : (menuWords N k).card ≤ (2*N)^k := by
  apply (Finset.card_image_le (s := Finset.univ) (f := List.ofFn (n := k)
    (α := Fin N × Bool))).trans
  simp [Fintype.card_prod,mul_comm]

end WordCode

end CutOverlaps.History.Junction
end

/-! The finite-n, event-weighted entropy estimate using the actual
original length. The event can depend on the entire process. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {N : ℕ}
open Report

namespace WordCode

variable (c : WordCode p S N)

variable [Countable A] [MeasurableSingletonClass A]

theorem size_price (u : 0 < N) (n : ℕ)
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]
    (i : Integrable (fun x => (c.size n x:ℝ)) ν) (q : FiniteCost ν (c.size n)) :
    H ν (reading A n) * Real.log 2 ≤ H ν (c.size n) * Real.log 2 +
      Real.log (2*N) * ∫ x, (c.size n x:ℝ) ∂ν := by
  let X := (reading A n).post c.encode
  have a : ∀ᵐ x ∂ν, X x ∈ menuWords N (c.size n x) := by
    filter_upwards with x
    change c.encode (chunk n x) ∈ menuWords N (c.serial (chunk n x)).length
    rw [←c.encode_length]
    exact menuWords_mem _
  have b : ∀ᵐ x ∂ν, Real.log (menuWords N (c.size n x)).card / Real.log 2 ≤
      (c.size n x:ℝ) * Real.log (2*N) / Real.log 2 := by
    filter_upwards with x
    have t := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr
      (menuWords_nonempty u (c.size n x)).card_pos)
      (Nat.cast_le.mpr (menuWords_card N (c.size n x)))
    rw [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,Real.log_pow] at t
    exact div_le_div_of_nonneg_right t log_two_pos.le
  obtain ⟨d,h⟩ := from_menu q (Y := X) (menuWords_nonempty u) a
    ((i.mul_const (Real.log (2*N))).div_const (Real.log 2)) b
  have e := finer (Y := reading A n) d (ae_of_all _ fun _ => ae_of_all _ fun _ z =>
    c.injective_encode (congrArg Prod.snd z))
  apply (mul_le_mul_of_nonneg_right (e.2.trans h) log_two_pos.le).trans
  rw [integral_div,integral_mul_const,add_mul,div_mul_cancel₀ _ log_two_pos.ne',
    mul_comm (Real.log _)]

theorem event_cost (u : 0 < N) (n : ℕ) {B : Set (Path A)} (m : MeasurableSet B) :
    p.μ.real B * H (ProbabilityTheory.cond p.μ B) (reading A n) * Real.log 2 ≤
      c.cap n + Real.log (2*N) * ∫ x in B, (c.size n x:ℝ) ∂p.μ := by
  have s := c.length_price n
  have h : (∫ x in B, info p.μ (c.size n) x ∂p.μ) * Real.log 2 ≤ c.cap n :=
    (mul_le_mul_of_nonneg_right (setIntegral_le_integral s.1
      (ae_of_all _ fun _ => bits_nn _ _ _)) log_two_pos.le).trans s.2
  apply le_trans _ (add_le_add h le_rfl)
  by_cases e : p.μ B = 0
  · simp [Measure.restrict_eq_zero.mpr e,Measure.real_def,e]
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond p.μ B) :=
    ProbabilityTheory.cond_isProbabilityMeasure e
  have pos : 0 < p.μ.real B := ENNReal.toReal_pos e (measure_ne_top _ _)
  have a := price_event m e s.1
  have b := c.size_price (ν := ProbabilityTheory.cond p.μ B) u n ((c.length_integrable n).restrict.smul_measure
    (ENNReal.inv_ne_top.mpr e)) a.1
  have k := b.trans (add_le_add (mul_le_mul_of_nonneg_right a.2 log_two_pos.le) le_rfl)
  unfold ProbabilityTheory.cond at k ⊢
  rw [integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,
    smul_eq_mul] at k
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left k pos.le).trans
  rw [← Measure.real_def]
  rw [mul_add,←mul_assoc,mul_inv_cancel_left₀ pos.ne',mul_left_comm (p.μ.real B)
    (Real.log _),mul_inv_cancel_left₀ pos.ne']

end WordCode

end CutOverlaps.History.Junction
end

/-! Integration of countable entropy in a family of source laws.
The source law is a mixture and no domination constant is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction
namespace Report

variable {Ω Z I : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} {ν : Measure Z} {κ : ProbabilityTheory.Kernel Z Ω}
    {f : Ω → ℝ} {X : Report Ω I} [Countable I]

theorem kernel_mean (e : κ ∘ₘ ν = μ) (i : Integrable f μ) :
    (∀ᵐ z ∂ν, Integrable f (κ z)) ∧
    Integrable (fun z => ∫ y, f y ∂κ z) ν ∧
      (∫ z, ∫ y, f y ∂κ z ∂ν) = ∫ y, f y ∂μ := by
  rw [←e] at i ⊢
  refine ⟨Measure.ae_integrable_of_integrable_comp i,?_⟩
  rw [Measure.comp_eq_comp_const_apply] at i ⊢
  exact ⟨i.integral_comp,(ProbabilityTheory.Kernel.integral_comp i).symm⟩

theorem entropy_measurable (κ : ProbabilityTheory.Kernel Z Ω) [IsSFiniteKernel κ] (X : Report Ω I) :
    Measurable (fun z => H (κ z) X) := by
  have m : Measurable (fun u : Z × Ω => info (κ u.1) X u.2) :=
    Conditional.select_m (X.pull (measurable_snd (α := Z)))
      (fun i => (((κ.measurable_coe (X.fibre_m i)).comp measurable_fst).ennreal_toReal.log.neg).div_const _)
  exact (m.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable

variable [IsProbabilityMeasure μ] [IsMarkovKernel κ]

theorem cost_on_kernel (e : κ ∘ₘ ν = μ) (c : FiniteCost μ X) :
    (∀ᵐ z ∂ν, FiniteCost (κ z) X ∧ H (κ z) X ≤ ∫ x, info μ X x ∂κ z) ∧
    Integrable (fun z => H (κ z) X) ν ∧
      (∫ z, H (κ z) X ∂ν) ≤ H μ X := by
  obtain ⟨i,j,k⟩ := kernel_mean e c
  have u : ∀ᵐ z ∂ν, ∀ᵐ x ∂κ z, 0 < mass μ X (X x) :=
    Measure.ae_ae_of_ae_comp (by rw [e]; exact live _ _)
  have a : ∀ᵐ z ∂ν, FiniteCost (κ z) X ∧ H (κ z) X ≤ ∫ x, info μ X x ∂κ z := by
    filter_upwards [i,u] with z iz uz
    exact predict (X := X) (nn μ X) (total μ X) iz (uz.mono fun _ hx => ⟨hx,rfl⟩)
  have l := a.mono fun _ h => h.2
  have h := j.mono_nonneg (entropy_measurable κ X).aestronglyMeasurable
    (ae_of_all _ fun _ => integral_nonneg fun _ => bits_nn _ _ _) l
  exact ⟨a,h,(integral_mono_ae h j l).trans_eq k⟩

end Report

end CutOverlaps.History.Junction
end

/-! Past-dependent prices. The same past and the same loss budget
are used over all kernels. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Law

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def pasts (p : Law A) := p.μ.map past

instance pasts_prob (p : Law A) : IsProbabilityMeasure p.pasts :=
  Measure.isProbabilityMeasure_map past_m.aemeasurable

abbrev fresh (p : Law A) := Slice.posterior p.μ past

theorem regroup (p : Law A) : p.fresh ∘ₘ p.pasts = p.μ := by
  rw [pasts,fresh,Slice.posterior,condDistrib_comp_map past_m.aemeasurable
    measurable_id.aemeasurable,Measure.map_id]

end Law

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

open Report
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def pastGrid (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) (n : ℕ) (z : Stream A) :=
  Report.H (p.fresh z) (Mesh.read (S.project_m V) (S.precision p n)) * Real.log 2

def pastLabel (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) (n : ℕ) (z : Stream A) :=
  S.label_cost (p.fresh z) V n

def pastError (S : Similarities A E) (p : Law A) (R : ℝ) (n : ℕ) (z : Stream A) :=
  S.fee p (p.fresh z) R n

def pastRatio (S : Similarities A E) (p : Law A) (n : ℕ) (z : Stream A) :=
  Report.H (p.fresh z) (S.scaleLabel n) * Real.log 2

theorem pastGrid_eq (S : Similarities A E) (p : Law A) (V : Submodule ℝ E)
    (n : ℕ) (z : Stream A) :
    S.pastGrid p V n z =
      Mesh.H (MetricFactor.conditioned p (S.project V) z) (S.precision p n) := by
  have f : MeasurePreserving (S.project V) (p.fresh z)
      (MetricFactor.conditioned p (S.project V) z) :=
    ⟨S.project_m _,(ProbabilityTheory.Kernel.map_apply p.fresh (S.project_m V) z).symm⟩
  rw [Mesh.H,←Report.h_pull f]
  rfl

theorem pastLabel_m (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) (n : ℕ) :
    Measurable (S.pastLabel p V n) :=
  (entropy_measurable p.fresh (S.label V n)).mul_const _

theorem pastGrid_m (S : Similarities A E) (p : Law A) (V : Submodule ℝ E) (n : ℕ) :
    Measurable (S.pastGrid p V n) :=
  (entropy_measurable p.fresh (Mesh.read (S.project_m V) (S.precision p n))).mul_const _

omit [BorelSpace E] in
theorem pastError_m (S : Similarities A E) (p : Law A) (R : ℝ) (n : ℕ) :
    Measurable (S.pastError p R n) := by
  have m := (reading A n).measurable (S.deviation p n)
  exact measurable_const.add (measurable_const.mul
    ((m.stronglyMeasurable.integral_kernel (κ := p.fresh)).measurable))

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pastRatio_m (S : Similarities A E) (p : Law A) (n : ℕ) :
    Measurable (S.pastRatio p n) :=
  (entropy_measurable p.fresh (S.scaleLabel n)).mul_const _

end Similarities

end CutOverlaps.History.Junction
end

/-! Posterior calibration at the Lyapunov scale. The full-measure
set is chosen before the projection, even for noninvariant kernels. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

theorem pastGrid_finite (V : Submodule ℝ E) (n : ℕ) (z : Stream A) :
    FiniteCost (p.fresh z) (Mesh.read (S.project_m V) (S.precision p n)) := by
  obtain ⟨R,r,h⟩ := d.bounded
  have f : MeasurePreserving (S.project V) (p.fresh z)
      ((p.fresh z).map (S.project V)) := ⟨S.project_m _,rfl⟩
  haveI : IsProbabilityMeasure ((p.fresh z).map (S.project V)) :=
    Measure.isProbabilityMeasure_map (S.project_m _).aemeasurable
  have b : ∀ᵐ y ∂(p.fresh z).map (S.project V), ‖y‖ ≤ R :=
    (ae_map_iff (S.project_m _).aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mpr
        (ae_of_all _ fun x => (projection_bound V _).trans (h x))
  exact cost_pull f (grid_bound r.le b _).1

theorem pastGrid_int (V : Submodule ℝ E) (n : ℕ) : Integrable (S.pastGrid p V n) p.pasts :=
  (cost_on_kernel p.regroup (d.grid_finite V _)).2.1.mul_const _

theorem pastLabel_int (V : Submodule ℝ E) (n : ℕ) :
    Integrable (S.pastLabel p V n) p.pasts :=
  (cost_on_kernel p.regroup
    (label_finite (S := S) (WordInfo.finite d.paid n) V)).2.1.mul_const _

omit [BorelSpace E] in
theorem pastError_int (R : ℝ) (n : ℕ) : Integrable (S.pastError p R n) p.pasts :=
  (integrable_const _).add
    ((kernel_mean p.regroup (d.deviation_integrable n)).2.1.const_mul _)

omit [BorelSpace E] in
theorem pastError_mean (R : ℝ) (n : ℕ) :
    (∫ z, S.pastError p R n z ∂p.pasts) = S.fee p p.μ R n := by
  have a := kernel_mean p.regroup (d.deviation_integrable n)
  unfold pastError Similarities.fee
  rw [integral_add (integrable_const _) (a.2.1.const_mul _),integral_const,probReal_univ,
    one_smul,integral_const_mul,a.2.2]

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pastRatio_int (n : ℕ) : Integrable (S.pastRatio p n) p.pasts :=
  (cost_on_kernel p.regroup (d.scalar_finite n)).2.1.mul_const _

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem pastRatio_mean (n : ℕ) :
    (∫ z, S.pastRatio p n z ∂p.pasts) ≤ S.scaleCost p n := by
  unfold pastRatio scaleCost
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (cost_on_kernel p.regroup
    (d.scalar_finite n)).2.2 log_two_pos.le

theorem past_comparison {R : ℝ} (r : 0 ≤ R) (h : ∀ x, ‖S.Y x‖ ≤ R) :
    ∀ᵐ z ∂p.pasts, ∀ n : ℕ, ∀ V : Submodule ℝ E,
      S.pastGrid p V n z ≤ S.pastLabel p V n z + S.pastError p R n z ∧
      |S.pastLabel p V n z - S.pastGrid p V n z| ≤
        S.pastRatio p n z + S.pastError p R n z := by
  apply ae_all_iff.mpr
  intro n
  filter_upwards [(cost_on_kernel p.regroup (WordInfo.finite d.paid n)).1,
      (cost_on_kernel p.regroup (d.scalar_finite n)).1,
      (kernel_mean p.regroup (d.deviation_integrable n)).1] with z cz sz iz V
  have a : S.pastGrid p V n z ≤ S.pastLabel p V n z + S.pastError p R n z :=
    grid_of_label r h cz.1 iz V
  have b : S.pastLabel p V n z ≤ S.pastRatio p n z + S.pastGrid p V n z + S.pastError p R n z :=
    label_of_grid r h sz.1 (d.pastGrid_finite V n z) iz
  have q : 0 ≤ S.pastRatio p n z := mul_nonneg (integral_nonneg fun _ =>
    bits_nn (p.fresh z) (S.scaleLabel n) _) log_two_pos.le
  exact ⟨a,abs_le.mpr ⟨by linarith only [a,q],by linarith only [b]⟩⟩

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Natural label entropy at a given past converges in L¹, hence
also in mean. The statement involves the actual regular conditional
laws and not a chosen countable refinement of the past. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

theorem pastGrid_limit (v : S.stable p V) :
    Tendsto (fun n => ∫ z, |S.pastGrid p V n z / n - Trip.chi p S.ρ * S.D p V| ∂p.pasts)
      atTop (𝓝 0) := by
  have h := Similarities.projected d.bounded v.2
  have b := MetricFactor.past_grid h d
  have l := (b.2.comp d.precision_large).const_mul (Trip.chi p S.ρ)
  rw [mul_zero] at l
  apply l.congr'
  filter_upwards with n
  rw [Function.comp_apply,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [←D_eq p h,S.pastGrid_eq,show ∀ x, Trip.chi p S.ρ * |x| = |Trip.chi p S.ρ * x| by
    intro x; rw [abs_mul,abs_of_pos d.positive_chi],mul_sub,precision,←div_div,
    mul_div_cancel₀ _ d.positive_chi.ne']

theorem pastNatural (v : S.stable p V) :
    Tendsto (fun n => ∫ z, |S.pastLabel p V n z / n - Trip.chi p S.ρ * S.D p V| ∂p.pasts)
      atTop (𝓝 0) := by
  obtain ⟨R,r,h⟩ := d.bounded
  let s := Trip.chi p S.ρ * S.D p V
  have l := (d.scalar_limit.add (d.fee_limit R)).add (d.pastGrid_limit v)
  rw [add_zero,add_zero] at l
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) l
  have i := ((d.pastLabel_int V n).div_const (n:ℝ)).sub (integrable_const s)
  have j := ((d.pastGrid_int V n).div_const (n:ℝ)).sub (integrable_const s)
  have u := (d.pastRatio_int n).add (d.pastError_int R n)
  let b := fun z => (S.pastRatio p n z + S.pastError p R n z) / n
  have ib : Integrable b p.pasts := u.div_const _
  have a : ∀ᵐ z ∂p.pasts, |S.pastLabel p V n z / n - s| ≤
      b z + |S.pastGrid p V n z / n - s| := by
    filter_upwards [d.past_comparison r.le h] with z hz
    apply (abs_sub_le _ (S.pastGrid p V n z / n) _).trans
    rw [←sub_div,abs_div,Nat.abs_cast]
    exact add_le_add (div_le_div_of_nonneg_right (hz n V).2 (Nat.cast_nonneg _)) le_rfl
  apply (integral_mono_ae i.abs (ib.add j.abs) a).trans
  rw [integral_add' ib j.abs]
  refine add_le_add ?_ le_rfl
  unfold b
  rw [integral_div,integral_add (d.pastRatio_int n) (d.pastError_int R n),
    d.pastError_mean,add_div]
  exact add_le_add (div_le_div_of_nonneg_right (d.pastRatio_mean n)
    (Nat.cast_nonneg _)) le_rfl

theorem pastLabel_mean (v : S.stable p V) :
    Tendsto (fun n => (∫ z, S.pastLabel p V n z ∂p.pasts) / n)
      atTop (𝓝 (Trip.chi p S.ρ * S.D p V)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (d.pastNatural v)
  rw [←integral_div]
  have a := norm_integral_le_integral_norm
    (μ := p.pasts) (fun z => S.pastLabel p V n z / n - Trip.chi p S.ρ * S.D p V)
  rw [integral_sub ((d.pastLabel_int V n).div_const _) (integrable_const _),
    integral_const,probReal_univ,one_smul] at a
  simpa only [Real.norm_eq_abs] using a

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! An affine hull of rank n is witnessed by n+1 points from
the actual support. Any independent tuple in that hull suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology Module Metric
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction

namespace Hulls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {L : AffineSubspace ℝ E}
  {n : ℕ}

omit [BorelSpace E] in
theorem sample [IsProbabilityMeasure ν] (e : affineSpan ℝ ν.support = L)
    (rank : finrank ℝ L.direction = n) :
    ∃ p : Fin (n+1) → E, (∀ i, p i ∈ ν.support) ∧ AffineIndependent ℝ p := by
  obtain ⟨s,h,eq,i⟩ := exists_affineIndependent ℝ E ν.support
  have ns : s.Nonempty := by
    obtain ⟨x,hx⟩ := (show ∀ᵐ x ∂ν, x ∈ ν.support from Measure.support_mem_ae).exists
    have m : x ∈ affineSpan ℝ s := eq.symm ▸ subset_affineSpan ℝ _ hx
    by_contra! bad
    simp [bad] at m
    exact m
  letI : Nonempty s := ns.to_subtype
  letI : Finite s := finite_of_fin_dim_affineIndependent ℝ i
  letI : Fintype s := Fintype.ofFinite s
  have q := i.finrank_vectorSpan_add_one
  rw [Subtype.range_coe,←direction_affineSpan,eq,e,rank] at q
  let a := (Fintype.equivFinOfCardEq q.symm).symm
  exact ⟨Subtype.val ∘ a,fun j => h (a j).property,i.comp_embedding a.toEmbedding⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem identifies (rank : finrank ℝ L.direction = n) {p : Fin (n+1) → E}
    (h : ∀ i, p i ∈ L) (i : AffineIndependent ℝ p) : affineSpan ℝ (range p) = L := by
  have a : affineSpan ℝ (range p) ≤ L := affineSpan_le.mpr (range_subset_iff.mpr h)
  refine AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le a) ?_)
    ⟨p 0,subset_affineSpan ℝ _ (mem_range_self _)⟩ a
  rw [direction_affineSpan,rank]
  exact i.finrank_vectorSpan (Fintype.card_fin _)

end Hulls

end CutOverlaps.History.Junction
end

/-! A tuple of independent samples from the ambient law has positive
probability of spanning each affine hull attained by a dominated
probability of the prescribed rank. -/

noncomputable section
open MeasureTheory Set Filter Topology Module Metric
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction

namespace Hulls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {L : AffineSubspace ℝ E}
  {n : ℕ}

def window (L : AffineSubspace ℝ E) (n : ℕ) : Set (Fin (n+1) → E) :=
  {p | AffineIndependent ℝ p} ∩ {p | ∀ i, p i ∈ L}

theorem window_m (L : AffineSubspace ℝ E) (n : ℕ) : MeasurableSet (window L n) := by
  refine (isOpen_setOf_affineIndependent.measurableSet).inter ?_
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i) L.closed_of_finiteDimensional.measurableSet

omit [BorelSpace E] in
theorem portion [IsProbabilityMeasure ν] (a : ν ≪ μ) (e : affineSpan ℝ ν.support = L)
    {x : E} (s : x ∈ ν.support) {r : ℝ} (hr : 0 < r) :
    μ (ball x r ∩ (L : Set E)) ≠ 0 := by
  intro z
  have b : ∀ᵐ y ∂ν, y ∈ ball x r → y ∈ (ball x r ∩ (L : Set E)) := by
    filter_upwards [Measure.support_mem_ae] with y hy h
    exact ⟨h,e ▸ subset_affineSpan ℝ _ hy⟩
  exact ((Measure.mem_support_iff_forall x).mp s _ (ball_mem_nhds x hr)).ne'
    (nonpos_iff_eq_zero.mp ((measure_mono_ae b).trans_eq (a z)))

omit [BorelSpace E] in
theorem witnessed [IsFiniteMeasure μ] [IsProbabilityMeasure ν] (a : ν ≪ μ)
    (e : affineSpan ℝ ν.support = L) (rank : finrank ℝ L.direction = n) :
    Measure.pi (fun _ : Fin (n+1) => μ) (window L n) ≠ 0 := by
  obtain ⟨p,s,i⟩ := sample e rank
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp
    (show IsOpen {p : Fin (n+1) → E | AffineIndependent ℝ p} from
      isOpen_setOf_affineIndependent) p i
  let B := fun j => ball (p j) r ∩ (L : Set E)
  have u : univ.pi B ⊆ window L n := by
    intro q h
    exact ⟨sub ((dist_pi_lt_iff hr).mpr fun j => (h j (mem_univ _)).1),
      fun j => (h j (mem_univ _)).2⟩
  intro z
  have q := measure_mono_null u z
  rw [Measure.pi_pi] at q
  exact (Finset.prod_ne_zero_iff.mpr fun j _ => portion a e (s j) hr) q

end Hulls

end CutOverlaps.History.Junction
end

/-! Only countably many affine hulls occur among the probability
laws absolutely continuous with respect to one finite reference law.
This avoids selecting a measurable basis of each moving affine hull. -/

noncomputable section
open MeasureTheory Set Filter Topology Module Metric
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction

namespace Hulls

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E} {L : AffineSubspace ℝ E}
  {n : ℕ}

def possible (μ : Measure E) :=
  {L : AffineSubspace ℝ E | ∃ ν : Measure E, IsProbabilityMeasure ν ∧
    ν ≪ μ ∧ affineSpan ℝ ν.support = L}

theorem countable_rank (μ : Measure E) [IsFiniteMeasure μ] (n : ℕ) :
    {L ∈ possible μ | finrank ℝ L.direction = n}.Countable := by
  let I := {L ∈ possible μ | finrank ℝ L.direction = n}
  let p := Measure.pi (fun _ : Fin (n+1) => μ)
  let B := fun i : I => window i.val n
  have m (i : I) : MeasurableSet (B i) := window_m _ _
  have a : Pairwise (Function.onFun Disjoint B) := by
    intro i j hij
    refine disjoint_left.mpr fun x hx hy => hij (Subtype.ext ?_)
    exact (identifies i.property.2 hx.2 hx.1).symm.trans
      (identifies j.property.2 hy.2 hy.1)
  have f := (tsum_meas_le_meas_iUnion_of_disjoint p m a).trans_lt (measure_lt_top _ _)
  have c := (Summable.countable_support_ennreal f.ne).image Subtype.val
  apply c.mono
  intro L h
  refine ⟨⟨L,h⟩,?_,rfl⟩
  obtain ⟨⟨ν,pr,ac,e⟩,rk⟩ := h
  exact witnessed ac e rk

theorem countable (μ : Measure E) [IsFiniteMeasure μ] : (possible μ).Countable := by
  apply (countable_iUnion (countable_rank μ)).mono
  intro L h
  exact mem_iUnion.mpr ⟨_,h,rfl⟩

end Hulls

end CutOverlaps.History.Junction
end
