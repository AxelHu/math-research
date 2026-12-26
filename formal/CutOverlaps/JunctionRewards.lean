import CutOverlaps.JunctionCodings

/-! Interface to the finite collection of actual bridges. We only
need one tuple of bridge words on a set of positive past mass.
Normalized inverse rotations are recorded by their action on vectors. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

def unturn (S : Similarities A E) (w : List A) (x : E) :=
  Trip.factor S.ρ w • (Trip.product S.f w).linear.symm x

def CommonPieces (S : Similarities A E) (p : Law A) : Prop :=
  ∀ (L : Finset (List A)) (ε : ℝ), 0 < ε →
    ∃ (u : List A → List A) (D : Set (Stream A)) (c C : ℝ),
      MeasurableSet D ∧ 0 < p.pasts.real D ∧ 0 < c ∧ 0 < C ∧
      (∀ w ∈ L, ∀ x, ‖x‖ ≤ 1 → dist (S.unturn (u w) x) (S.unturn w x) ≤ ε) ∧
      ∀ᵐ z ∂p.pasts, z ∈ D →
        ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ν ≤ ENNReal.ofReal C • S.measure p ∧
          ∀ w ∈ L, ENNReal.ofReal c • ν.map (points S.f (u w)) ≤ S.pointLaw p z

/-- One extra line in the orthogonal realization of the quotient. -/
def Lines (S : Similarities A E) (p : Law A) (W : Submodule ℝ E) : Set (Submodule ℝ E) :=
  {V | W ≤ V ∧ V ≤ (S.carrier p).direction ∧
    Module.finrank ℝ V = Module.finrank ℝ W + 1}

end Similarities

end CutOverlaps.History.Junction
end

/-! The complete past at each deterministic cut. The refinement
statement is literal equality on pairs of paths. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

def atCut (n : ℕ) (x : Path A) := past (shift n x)

theorem measurable (n : ℕ) : Measurable (atCut (A := A) n) :=
  past_m.comp (measurable_shift _)

theorem moves (p : Law A) (n : ℕ) : MeasurePreserving (atCut n) p.μ p.pasts :=
  (show MeasurePreserving past p.μ p.pasts from ⟨past_m,rfl⟩).comp (p.moves n)

omit [MeasurableSpace A] in
theorem equals (n : ℕ) (x y : Path A) : atCut n x = atCut n y ↔
    past x = past y ∧ chunk n x = chunk n y := by
  induction n generalizing x y with
  | zero => simp [atCut,chunk]
  | succ n ih =>
    have e (z : Path A) : atCut (n+1) z = atCut n (shift 1 z) := by
      unfold atCut
      simp only [add_at,Nat.cast_add,Nat.cast_one,add_comm]
    simp only [e,ih,MetricFactor.past_next,WordInfo.first,List.cons.injEq,and_assoc]

omit [MeasurableSpace A] in
theorem earlier (l : i ≤ n) (e : atCut n x = atCut n y) : atCut i x = atCut i y := by
  have g := Trip.past_shift e (i-n) (by omega)
  simpa only [add_at,add_sub_cancel,add_sub_cancel_left,show (n:ℤ)+(i-n)=i by omega]
    using g

omit [MeasurableSpace A] in
theorem same (l : i + m ≤ n) (e : atCut n x = atCut n y) :
    chunk m (shift i x) = chunk m (shift i y) := by
  have b := earlier l e
  have h : atCut m (shift i x) = atCut m (shift i y) := by
    simpa only [atCut,add_at,Nat.cast_add] using b
  exact ((equals _ _ _).mp h).2

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def posterior (p : Law A) : Conditional p.μ past := by
  letI := upgradeStandardBorel (Stream A)
  exact Conditional.given p.μ past_m

def now (p : Law A) (n : ℕ) : Conditional p.μ (atCut n) := by
  letI := upgradeStandardBorel (Stream A)
  exact (posterior p).advance past_m (p.moves n) (p.moves_back n) (ahead n)

theorem row (p : Law A) (n : ℕ) (x : Path A) :
    (now p n).row x = (p.fresh (atCut n x)).map (shift (-(n:ℤ))) := by
  unfold now Conditional.advance
  rw [ProbabilityTheory.Kernel.comap_apply,ProbabilityTheory.Kernel.map_apply _
    (measurable_shift _)]
  rfl

end Clock

end CutOverlaps.History.Junction
end

/-! A single exceptional set for reconditioning, independent of
the observable. This is needed for uncountably many directions. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Conditional

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → X} {V : Ω → Y}

theorem remixed (K : Conditional μ U) (L : Conditional μ V)
    (refines : ∀ x y, V x = V y → U x = U y) :
    ∀ᵐ x ∂μ, K.row x = L.row ∘ₘ K.row x := by
  refine together (μ := μ) (f := fun x => K.row x) (g := fun x => L.row ∘ₘ K.row x) ?_
  intro B mB
  filter_upwards [K.event L MeasurableSet.univ mB refines (fun _ _ _ => Iff.rfl)] with x hx
  rw [univ_inter,Measure.restrict_univ] at hx
  rw [Measure.bind_apply mB (ProbabilityTheory.Kernel.aemeasurable _)]
  exact hx

end Conditional

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem later (p : Law A) (n : ℕ) :
    ∀ᵐ z ∂p.pasts, p.fresh z = (now p n).row ∘ₘ p.fresh z := by
  letI := upgradeStandardBorel (Stream A)
  have a := (posterior p).remixed (now p n) (fun _ _ h => ((equals _ _ _).mp h).1)
  filter_upwards [Slice.conditional_ae past_m a,Slice.realized (μ := p.μ) past_m] with z hz ez
  obtain ⟨x,hx,ex⟩ := (hz.and ez).exists
  have e : (posterior p).row x = p.fresh z := by
    change p.fresh (past x) = _
    rw [ex]
  rwa [e] at hx

structure Regular (p : Law A) (z : Stream A) : Prop where
  here : ∀ᵐ x ∂p.fresh z, past x = z
  stable : ∀ n, (now p n).row ∘ₘ p.fresh z = p.fresh z
  knows : ∀ n, ∀ᵐ x ∂p.fresh z, ∀ᵐ y ∂(now p n).row x, atCut n y = atCut n x

theorem regular (p : Law A) : ∀ᵐ z ∂p.pasts, Regular p z := by
  letI := upgradeStandardBorel (Stream A)
  filter_upwards [Slice.realized (μ := p.μ) past_m,
    ae_all_iff.mpr (later p),
    ae_all_iff.mpr (fun n => Slice.conditional_ae past_m (now p n).fibre)] with z hz ez fz
  exact ⟨hz,fun n => (ez n).symm,fz⟩

theorem ongoing {P : Stream A → Prop} (h : ∀ᵐ z ∂p.pasts, P z) :
    ∀ᵐ z ∂p.pasts, ∀ n : ℕ, ∀ᵐ x ∂p.fresh z, P (atCut n x) :=
  ae_all_iff.mpr fun n =>
    Slice.conditional_ae past_m ((moves p n).quasiMeasurePreserving.ae h)

end Clock

end CutOverlaps.History.Junction
end

/-! An exponential supermartingale test on one residue class. We
condition on the true past at each start, for a deterministic number
of disjoint blocks. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def weight (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem weight_m : Measurable weight := measurable_id.exp.ennreal_ofReal

theorem weight_add (x y : ℝ) : weight (x+y) = weight x * weight y := by
  rw [weight,weight,weight,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos x).le]

def packet (m j k : ℕ) (φ : ℕ → Path A → ℝ) (x : Path A) :=
  ∑ i ∈ Finset.range k, φ (j+i*m) x

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] in
theorem packet_m {φ : ℕ → Path A → ℝ} (mφ : ∀ i, Measurable (φ i)) (m j k : ℕ) :
    Measurable (packet m j k φ) := Finset.measurable_sum _ (fun _ _ => mφ _)

structure Fair (p : Law A) (z : Stream A) (m : ℕ) (φ : ℕ → Path A → ℝ) : Prop where
  meas : ∀ i, Measurable (φ i)
  reads : ∀ i x y, atCut (i+m) x = atCut (i+m) y → φ i x = φ i y
  limit : ∀ i, ∀ᵐ x ∂p.fresh z,
    (∫⁻ y, weight (φ i y) ∂(now p i).row x) ≤ 1

variable {z : Stream A} {φ : ℕ → Path A → ℝ}

theorem estimate (h : Regular p z) (f : Fair p z m φ) (j k : ℕ) :
    (∫⁻ x, weight (packet m j k φ x) ∂p.fresh z) ≤ 1 := by
  induction k with
  | zero => simp [packet,weight]
  | succ k ih =>
    let n := j+k*m
    let g := fun x => weight (packet m j k φ x)
    let b := fun x => weight (φ n x)
    have eq (x : Path A) : weight (packet m j (k+1) φ x) = g x * b x := by
      rw [packet,Finset.sum_range_succ,weight_add]
      rfl
    simp_rw [eq]
    have mb : Measurable b := weight_m.comp (f.meas n)
    have mg : Measurable g := weight_m.comp (packet_m f.meas _ _ _)
    have t : (∫⁻ x, g x * b x ∂p.fresh z) =
        ∫⁻ x, ∫⁻ y, g y * b y ∂(now p n).row x ∂p.fresh z := by
      rw [←Measure.lintegral_bind (ProbabilityTheory.Kernel.aemeasurable _)
        (mg.mul mb).aemeasurable,h.stable]
    rw [t]
    refine le_trans (b := ∫⁻ x, g x ∂p.fresh z) (lintegral_mono_ae ?_) ih
    filter_upwards [h.knows n,f.limit n] with x hx lx
    have e : ∀ᵐ y ∂(now p n).row x, g y * b y = g x * b y := by
      filter_upwards [hx] with y hy
      refine congrArg (· * b y) (congrArg weight (Finset.sum_congr rfl ?_))
      intro i hi
      have a := Nat.mul_le_mul_right m (Finset.mem_range.mp hi : i+1 ≤ k)
      rw [Nat.succ_mul] at a
      exact f.reads _ _ _ (earlier (by unfold n; omega) hy)
    rw [lintegral_congr_ae e,lintegral_const_mul _ mb]
    exact (mul_le_mul_right lx (g x)).trans_eq (mul_one _)

theorem upper_tail (h : Regular p z) (f : Fair p z m φ) (j k : ℕ) (r : ℝ) :
    (p.fresh z).real {x | r ≤ packet m j k φ x} ≤ Real.exp (-r) := by
  have a := (mul_meas_ge_le_lintegral
    (weight_m.comp (packet_m f.meas m j k)) (weight r)).trans (estimate h f j k)
  have b := ENNReal.toReal_mono ENNReal.one_ne_top a
  rw [ENNReal.toReal_mul,weight,ENNReal.toReal_ofReal (Real.exp_pos _).le,ENNReal.toReal_one] at b
  rw [Real.exp_neg,←one_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (Real.exp_pos _).le) b
  intro x hx
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hx)

end Clock

end CutOverlaps.History.Junction
end

/-! An exponential estimate with one unit of drift, uniform over
bounded block rewards. The lower estimate can vary with the past. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

theorem from_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : Integrable (fun x => Real.exp (f x)) μ)
    (e : (∫ x, Real.exp (f x) ∂μ) ≤ 1) : (∫⁻ x, weight (f x) ∂μ) ≤ 1 := by
  rw [←ENNReal.ofReal_one]
  have a := ENNReal.ofReal_le_ofReal e
  rwa [ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x =>
    (Real.exp_pos _).le)] at a

def slope (B : ℝ) := ((B+1)^2)⁻¹

theorem slope_pos {B : ℝ} (h : 0 ≤ B) : 0 < slope B := by
  unfold slope
  positivity

theorem minorant {u v B : ℝ} (hu : u ∈ Icc 0 B) (hv : v ∈ Icc 0 B) :
    Real.exp (slope B * (u-v-1)) ≤ 1 + slope B * (u-v) := by
  have q := hu.1.trans hu.2
  have p := slope_pos q
  have c : slope B * (B+1)^2 = 1 := inv_mul_cancel₀ (by positivity)
  have d : |u-v-1| ≤ B+1 := abs_le.mpr ⟨by linarith [hu.1,hv.2],by linarith [hu.2,hv.1]⟩
  have e : |slope B * (u-v-1)| ≤ slope B * (B+1) := by
    rw [abs_mul,abs_of_pos p]
    exact mul_le_mul_of_nonneg_left d p.le
  have l : slope B * (B+1) ≤ 1 := by
    refine le_trans (b := slope B * (B+1)^2) ?_ c.le
    exact mul_le_mul_of_nonneg_left (by nlinarith) p.le
  have a := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (e.trans l))
  have b := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs,mul_pow _ (B+1),show slope B ^ 2 * (B+1)^2 = slope B by
    rw [pow_two (slope B),mul_assoc,c,mul_one]] at b
  linarith

theorem center {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B u : ℝ} {r : Ω → ℝ} (mr : Measurable r)
    (hu : u ∈ Icc 0 B) (bound : ∀ x, r x ∈ Icc 0 B)
    (e : u ≤ ∫ x, r x ∂μ) :
    (∫⁻ x, weight (slope B * (u-r x-1)) ∂μ) ≤ 1 := by
  have ir := (integrable_const (μ := μ) B).mono_nonneg mr.aestronglyMeasurable
    (ae_of_all _ fun x => (bound x).1) (ae_of_all _ fun x => (bound x).2)
  have it := (integrable_const (μ := μ) (1:ℝ)).add
    (((integrable_const (μ := μ) u).sub ir).const_mul (slope B))
  have m : Measurable (fun x => Real.exp (slope B * (u-r x-1))) :=
    ((measurable_const.sub mr).sub_const _).const_mul _ |>.exp
  have h := ae_of_all μ fun x => minorant hu (bound x)
  have ie := it.mono_nonneg m.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le) h
  apply from_mean ie
  refine (integral_mono_ae ie it h).trans ?_
  rw [integral_add' (integrable_const _)
    (((integrable_const u).sub ir).const_mul _),integral_const_mul,
    integral_sub' (integrable_const u) ir]
  simp only [integral_const,probReal_univ,one_smul]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (slope_pos (hu.1.trans hu.2)).le (sub_nonpos.mpr e))

end Clock

end CutOverlaps.History.Junction
end

/-! All starts, obtained by splitting into disjoint residues. No
assumption on ergodicity of a power is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Clock

variable {n k m i j : ℕ} {x y : Path A}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

def score (n : ℕ) (φ : ℕ → Path A → ℝ) (x : Path A) :=
  ∑ i ∈ Finset.range n, φ i x

omit [Countable A] [MeasurableSingletonClass A] [Nonempty A] [MeasurableSpace A] in
theorem by_residue (m k : ℕ) (φ : ℕ → Path A → ℝ) (x : Path A) :
    score (k*m) φ x = ∑ j ∈ Finset.range m, packet m j k φ x := by
  unfold score packet
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih]
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]

variable {z : Stream A} {φ : ℕ → Path A → ℝ}

theorem score_m (f : Fair p z m φ) (n : ℕ) : Measurable (score n φ) :=
  Finset.measurable_sum _ (fun _ _ => f.meas _)

theorem score_eq (f : Fair p z m φ) (e : atCut (n+m) x = atCut (n+m) y) :
    score n φ x = score n φ y := by
  apply Finset.sum_congr rfl
  intro i hi
  exact f.reads _ _ _ (earlier (Nat.add_le_add_right (Finset.mem_range.mp hi).le _) e)

theorem score_tail (h : Regular p z) (f : Fair p z m φ) (hm : 0 < m) (k : ℕ) (r : ℝ) :
    (p.fresh z).real {x | m * r ≤ score (k*m) φ x} ≤ m * Real.exp (-r) := by
  let D := fun j => {x | r ≤ packet m j k φ x}
  have b : {x | m * r ≤ score (k*m) φ x} ⊆ ⋃ j ∈ Finset.range m, D j := by
    intro x hx
    change m * r ≤ _ at hx
    rw [by_residue] at hx
    by_contra hn
    have l : (∑ j ∈ Finset.range m, packet m j k φ x) < ∑ _j ∈ Finset.range m, r :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne')
        fun j hj => lt_of_not_ge fun e =>
          hn (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,e⟩⟩)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at l
    exact (not_lt_of_ge hx) l
  apply (measureReal_mono b (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le (Finset.range m) D).trans
  exact (Finset.sum_le_sum (fun j _ => upper_tail h f j k r)).trans_eq (by simp)

end Clock

end CutOverlaps.History.Junction
end

/-! Menu cancellation. Off the list we can replace the reward by
zero and pay an additional binary flag. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

namespace Report
variable {Ω I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [Countable I] [Countable J] {X : Report Ω I} {Y : Report Ω J}

def priceDiff (μ : Measure Ω) (X : Report Ω I) (Y : Report Ω J) (x : Ω) :=
  (info μ (X.pair Y) x - info μ X x) * Real.log 2

omit [Countable I] [Countable J] [IsProbabilityMeasure μ] in
theorem exp_diff {x : Ω} (a : 0 < mass μ X (X x))
    (b : 0 < mass μ (X.pair Y) (X.pair Y x)) :
    Real.exp (priceDiff μ X Y x) = mass μ X (X x) / mass μ (X.pair Y) (X.pair Y x) := by
  rw [priceDiff,info,info,bits,bits,←sub_div,div_mul_cancel₀ _ log_two_pos.ne',
    neg_sub_neg,Real.exp_sub,Real.exp_log a,Real.exp_log b]

theorem cancels {B : I → Finset J} (h : ∀ i, (B i).Nonempty)
    {C : ℝ} (q : ∀ i, Real.log (B i).card + Real.log 2 ≤ C)
    {f : Ω → ℝ} (m : Measurable f)
    (le : ∀ᵐ x ∂μ, f x ≤ 0 ∨ (Y x ∈ B (X x) ∧ f x ≤ priceDiff μ X Y x)) :
    (∫⁻ x, Clock.weight (f x-C) ∂μ) ≤ 1 := by
  have s := menu_sum (nn μ X) (total μ X) h
  have pos (i : I × J) : 0 ≤ menu (mass μ X) B i := by
    unfold menu
    split
    · exact div_nonneg (nn _ _ _) (Nat.cast_nonneg _)
    exact le_rfl
  let r := ratio μ (X.pair Y) (menu (mass μ X) B)
  obtain ⟨i,t⟩ := ratio_estimate μ (X.pair Y) pos s.summable 1 s.tsum_eq.le
  have b : ∀ᵐ x ∂μ, Real.exp (f x-C) ≤ (1+r x)/2 := by
    filter_upwards [le,live μ X,live μ (X.pair Y)] with x hx px py
    have p : 0 ≤ r x := div_nonneg (pos _) py.le
    have a := q (X x)
    rcases hx with hx | ⟨hx,hf⟩
    · have u : f x-C ≤ -Real.log 2 := by linarith [Real.log_natCast_nonneg (B (X x)).card]
      apply (Real.exp_le_exp.mpr u).trans
      rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]
      linarith
    have u : f x-C ≤ priceDiff μ X Y x - (Real.log (B (X x)).card + Real.log 2) :=
      sub_le_sub hf a
    apply (Real.exp_le_exp.mpr u).trans
    have g : 0 < ((B (X x)).card : ℝ) := Nat.cast_pos.mpr (h _).card_pos
    rw [Real.exp_sub,exp_diff px py,Real.exp_add,Real.exp_log g,
      Real.exp_log (by norm_num : (0:ℝ) < 2)]
    refine le_trans (b := r x/2) ?_ (by linarith)
    have e : r x = mass μ X (X x) / (B (X x)).card / mass μ (X.pair Y) (X.pair Y x) := by
      unfold r ratio menu
      simp only [pair,if_pos hx]
    rw [e]
    exact le_of_eq (by ring)
  have u : Integrable (fun x => (1+r x)/2) μ := ((integrable_const _).add i).div_const _
  have v := u.mono_nonneg (m.sub_const C).exp.aestronglyMeasurable
    (ae_of_all _ fun _ => (Real.exp_pos _).le) b
  apply Clock.from_mean v
  apply (integral_mono_ae v u b).trans
  rw [integral_div,integral_add (integrable_const _) i]
  simp only [integral_const,probReal_univ,one_smul]
  linarith

end Report

end CutOverlaps.History.Junction
end

/-! A bounded reward on a fresh block. Both the clipping threshold
and the loss threshold may be taken after choosing its length. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {m : ℕ} {B : ℝ} {ν : Measure (Path A)}

def signalGrid (S : Similarities A E) (V : Submodule ℝ E) (m : ℕ) :=
  Mesh.read (S.mark_m V m) 0

def activeWord (S : Similarities A E) (B : ℝ) (w : List A) :=
  Real.exp (-B) ≤ Trip.factor S.ρ w

def reward (S : Similarities A E) (ν : Measure (Path A)) (V : Submodule ℝ E)
    (m : ℕ) (B : ℝ) (x : Path A) :=
  if S.activeWord B (chunk m x) then
    max 0 (min B (priceDiff ν (S.scaleLabel m) (S.signalGrid V m) x)) else 0

def dropped (S : Similarities A E) (ν : Measure (Path A))
    (m : ℕ) (B : ℝ) (x : Path A) :=
  if S.activeWord B (chunk m x) ∧ info ν (reading A m) x * Real.log 2 ≤ B then 0
  else info ν (reading A m) x * Real.log 2

omit [Nonempty A] in
theorem reward_range (pb : 0 ≤ B) (x : Path A) : S.reward ν V m B x ∈ Icc 0 B := by
  unfold reward
  split
  · exact ⟨le_max_left _ _,max_le pb (min_le_left _ _)⟩
  exact ⟨le_rfl,pb⟩

omit [Nonempty A] in
theorem reward_same {x y : Path A} (e : chunk m x = chunk m y) :
    S.reward ν V m B x = S.reward ν V m B y := by
  simp only [reward,priceDiff,info,scaleLabel,signalGrid,Mesh.read,cell,Report.point,
    Report.pair,post,reading,Report.pull,mark,e]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSingletonClass A]
    [Nonempty A] in
theorem price_m (X : Report (Path A) (List A)) (Y : Report (Path A) (Mesh.Index E))
    : Measurable (priceDiff ν X Y) :=
  ((info_m ν (X.pair Y)).sub (info_m ν X)).mul_const _

omit [Nonempty A] in
theorem reward_m (ν : Measure (Path A)) (V : Submodule ℝ E)
    (m : ℕ) (B : ℝ) : Measurable (S.reward ν V m B) :=
  Measurable.ite (chunk_m _ _) (measurable_const.max
    (measurable_const.min (price_m _ _))) measurable_const

theorem reward_move (S : Similarities A E) (p : Law A) (V : Submodule ℝ E)
    (m : ℕ) (B : ℝ) : Measurable (fun x => S.reward (p.fresh (past x)) V m B x) := by
  have a := (Clock.posterior p).surprise_m (S.label V m)
  have b := (Clock.posterior p).surprise_m (S.scaleLabel m)
  exact Measurable.ite (chunk_m _ _) (measurable_const.max
    (measurable_const.min ((a.sub b).mul_const _))) measurable_const

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem dropped_move (S : Similarities A E) (p : Law A) (m : ℕ) (B : ℝ) :
    Measurable (fun x => S.dropped (p.fresh (past x)) m B x) := by
  have a := ((Clock.posterior p).surprise_m (reading A m)).mul_const (Real.log 2)
  exact Measurable.ite ((chunk_m m (S.activeWord B)).inter (measurableSet_le a (measurable_const (a := B))))
    measurable_const a

end Similarities

end CutOverlaps.History.Junction
end

/-! Truncation costs only a tail of the actual word surprise,
independently of the projection. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

variable {m : ℕ} {B : ℝ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]

omit [Nonempty A] in
theorem reward_int (pb : 0 ≤ B) :
    Integrable (S.reward ν V m B) ν :=
  (integrable_const B).mono_nonneg (reward_m ν V m B).aestronglyMeasurable
    (ae_of_all _ fun x => (reward_range pb x).1) (ae_of_all _ fun x => (reward_range pb x).2)

omit [Nonempty A] in
theorem reward_lower (pb : 0 ≤ B) :
    ∀ᵐ x ∂ν, (info ν (S.label V m) x - info ν (S.scaleLabel m) x) * Real.log 2 ≤
      S.reward ν V m B x + S.dropped ν m B x := by
  filter_upwards [live ν (reading A m)] with x hx
  have h : info ν (S.label V m) x ≤ info ν (reading A m) x := by
    apply bits_le hx (measureReal_mono ?_ (measure_ne_top _ _))
    intro y hy
    exact congrArg (fun w => (S.scalar w,Mesh.key 0 (S.offset V w))) hy
  have l := mul_le_mul_of_nonneg_right ((sub_le_self _
    (show 0 ≤ info ν (S.scaleLabel m) x from bits_nn _ _ _)).trans h) log_two_pos.le
  unfold dropped
  split
  · next hx =>
      rw [reward,if_pos hx.1,add_zero]
      exact le_max_of_le_right (le_min (l.trans hx.2) le_rfl)
  exact l.trans (le_add_of_nonneg_left (reward_range pb x).1)

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dropped_bound (S : Similarities A E) (ν : Measure (Path A)) [IsProbabilityMeasure ν]
    (m : ℕ) (B : ℝ) (x : Path A) :
    ‖S.dropped ν m B x‖ ≤ info ν (reading A m) x * Real.log 2 := by
  have q : 0 ≤ info ν (reading A m) x * Real.log 2 := mul_nonneg (bits_nn _ _ _) log_two_pos.le
  unfold dropped
  split
  · rwa [norm_zero]
  exact (Real.norm_of_nonneg q).le

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem eventually_kept (S : Similarities A E) (ν : Measure (Path A)) (m : ℕ) (x : Path A) :
    ∀ᶠ B : ℕ in atTop, S.dropped ν m B x = 0 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (-Real.log (Trip.factor S.ρ (chunk m x)))),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (info ν (reading A m) x * Real.log 2))] with B h g
  apply if_pos
  exact ⟨(Real.exp_le_exp.mpr (neg_le.mp h)).trans_eq (Real.exp_log (Trip.factor_pos S.pos _)),g⟩

end Similarities

end CutOverlaps.History.Junction
end

/-! A common integrable loss budget, with mean tending to zero at
fixed block length. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}
variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
namespace Similarities
open Mesh Report

def missed (S : Similarities A E) (p : Law A) (m : ℕ) (B : ℝ) (x : Path A) :=
  S.dropped (p.fresh (past x)) m B x

def clipping (S : Similarities A E) (p : Law A) (m : ℕ) (B : ℝ) (z : Stream A) :=
  ∫ x, S.missed p m B x ∂p.fresh z

end Similarities

namespace IntegrableWords
open Similarities Mesh Report
variable (d : IntegrableWords p S)
include d

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem missed_int (m : ℕ) (B : ℝ) : Integrable (S.missed p m B) p.μ := by
  have i := ((Clock.posterior p).cost _ (WordInfo.finite d.paid m)).1.mul_const (Real.log 2)
  exact i.mono' (S.dropped_move p m B).aestronglyMeasurable
    (ae_of_all _ fun x => S.dropped_bound _ m B x)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem clip_int (m : ℕ) (B : ℝ) : Integrable (S.clipping p m B) p.pasts :=
  (kernel_mean p.regroup (d.missed_int m B)).2.1

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem clip_loss (m : ℕ) :
    Tendsto (fun B : ℕ => ∫ z, S.clipping p m B z ∂p.pasts) atTop (𝓝 0) := by
  have i := ((Clock.posterior p).cost _ (WordInfo.finite d.paid m)).1.mul_const (Real.log 2)
  have h := tendsto_integral_of_dominated_convergence (μ := p.μ)
    (F := fun B : ℕ => S.missed p m B) (f := fun _ => (0:ℝ)) _
    (fun B => (d.missed_int m B).aestronglyMeasurable) i
    (fun B => ae_of_all _ fun x => S.dropped_bound _ m B x)
    (ae_of_all _ fun x => tendsto_const_nhds.congr' ((S.eventually_kept (p.fresh (past x)) m x).mono fun _ h => h.symm))
  rw [integral_zero] at h
  exact h.congr (fun B => (kernel_mean p.regroup (d.missed_int m B)).2.2.symm)

theorem lower_mean (m : ℕ) {B : ℝ} (pb : 0 ≤ B) :
    ∀ᵐ z ∂p.pasts, ∀ V : Submodule ℝ E, S.pastLabel p V m z - S.pastRatio p m z -
      S.clipping p m B z ≤ ∫ x, S.reward (p.fresh z) V m B x ∂p.fresh z := by
  filter_upwards [Clock.regular p,(cost_on_kernel p.regroup (WordInfo.finite d.paid m)).1,
    (cost_on_kernel p.regroup (d.scalar_finite m)).1,
    (kernel_mean p.regroup (d.missed_int m B)).1] with z rz h i j
  intro V
  have c := label_finite (S := S) h.1 V
  have u := (Integrable.sub c i.1).mul_const (Real.log 2)
  have v := reward_int (S := S) (V := V) (m := m) (ν := p.fresh z) pb
  rw [sub_le_iff_le_add,pastLabel,pastRatio,label_cost,←sub_mul,Report.H,Report.H,
    ←integral_sub' c i.1,←integral_mul_const,clipping,←integral_add v j]
  apply integral_mono_ae u (v.add j)
  filter_upwards [rz.here,reward_lower (S := S) (V := V) (m := m) pb] with x ex ax
  simp only [Pi.add_apply,missed,ex]
  exact ax

end IntegrableWords

end CutOverlaps.History.Junction
end
