import CutOverlaps.Fraction
import CutOverlaps.RotationForecast

/-! Charge changes of conditional expectations of a bounded
statistic to a constant and a multiple of the divergence. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}

omit [IsFiniteMeasure μ] in
theorem mean_div (S : Set Ω) (g : Ω → ℝ) (b : ℝ) :
    Step.mean μ S (fun x => g x / b) = Step.mean μ S g / b := by
  rw [Step.mean,Step.mean,integral_div]
  ring

theorem tilted {b : ℝ} (one : 1 ≤ b) (mS : MeasurableSet S) {g : Ω → ℝ}
    (kn : F.Known g) (rg : ∀ x, g x ∈ Icc 0 b) (C : Cells Ω) :
    (∫ x in S, forecast μ C g x ∂μ) ≤ (∫ x in S, g x ∂μ) +
      μ.real S + (2*b^2*Real.log 2) * Forecast.price μ F C S := by
  have pos := zero_lt_one.trans_le one
  have unit (x) : g x / b ∈ Icc 0 1 :=
    ⟨div_nonneg (rg x).1 pos.le,(div_le_one pos).mpr (rg x).2⟩
  have small : |-(1/(2*b))| ≤ 1/2 := by
    rw [abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1/(2*b))]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [one])
  have a := tilt_cost μ (C:=C) mS (kn.comp (fun z => z/b)) unit small
  have eq : forecast μ C (fun x => g x / b) = fun x => forecast μ C g x / b :=
    funext fun _ => mean_div μ _ g b
  rw [eq,mean_div,mean_div] at a
  have fee := mul_le_mul_of_nonneg_left a (show 0 ≤ 2*b^2 by positivity)
  rw [←weighted μ S g,←weighted μ S (forecast μ C g)]
  field_simp at fee
  linarith only [fee]

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! A row with at most q possible answers loses at most one nat
of expected surprise upon clipping at a fixed level. The bound is
uniform even when some positive answers are arbitrarily unlikely. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast

def cap (q : ℕ) := |bits (1/(q:ℝ))| + 1
def clip (q : ℕ) (x : ℝ) := min (max 0 x) (cap q)

theorem cap_one (q : ℕ) : 1 ≤ cap q := le_add_of_nonneg_left (abs_nonneg _)

theorem cap_pos (q : ℕ) : 0 < cap q := zero_lt_one.trans_le (cap_one q)

theorem clip_bound (q : ℕ) (x : ℝ) : clip q x ∈ Icc 0 (cap q) :=
  ⟨le_min (le_max_left _ _) (cap_pos q).le,min_le_right _ _⟩

theorem overpay {w a : ℝ} {q : ℕ} (live : 0 < q) (pos : 0 < w) (le : w ≤ a) :
    w * ((bits w - bits a) - clip q (bits w - bits a)) ≤ a * (1/q) / Real.log 2 := by
  have pa := pos.trans_le le
  have pq : 0 < (1:ℝ)/q := by positivity
  have nonneg : 0 ≤ a * (1/q) / Real.log 2 := div_nonneg (by positivity) log_two_pos.le
  by_cases h : bits w - bits a ≤ cap q
  · exact (mul_nonpos_of_nonneg_of_nonpos pos.le
      (sub_nonpos.mpr (le_min (le_max_right _ _) h))).trans nonneg
  have eq : clip q (bits w - bits a) = cap q :=
    min_eq_right ((le_of_not_ge h).trans (le_max_right _ _))
  rw [eq]
  have cap_le : bits (1/(q:ℝ)) ≤ cap q :=
    (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left cap_le _) pos.le)
  have a₁ := Real.log_le_sub_one_of_pos (div_pos (mul_pos pa pq) pos)
  rw [Real.log_div (by positivity) pos.ne',Real.log_mul pa.ne' pq.ne'] at a₁
  have a₂ := (mul_le_mul_of_nonneg_right a₁ pos.le)
  rw [sub_mul _ 1,div_mul_cancel₀ _ pos.ne',one_mul] at a₂
  rw [le_div_iff₀ log_two_pos]
  unfold bits
  rw [mul_assoc,sub_mul,sub_mul,div_mul_cancel₀ _ log_two_pos.ne',
    div_mul_cancel₀ _ log_two_pos.ne',div_mul_cancel₀ _ log_two_pos.ne']
  linarith only [a₂,pos]

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! Row-wise estimate for any two finite observations; lists are
only required within each conditioning atom. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}

def clipped (Y C : Cells Ω) (q : ℕ) (x : Ω) := clip q (score μ univ Y C x)

omit [IsFiniteMeasure μ] in
theorem clipped_known (Y C : Cells Ω) (q : ℕ) : (C.pair Y).Known (clipped μ Y C q) :=
  (Known.score μ Y C).comp (clip q)

theorem clipped_row (h : Lists Y C q) (live : 0 < q) (hb : B ∈ C.parts) :
    entropy μ B Y (blank _) ≤ (∫ x in B, clipped μ Y C q x ∂μ) +
      μ.real B / Real.log 2 := by
  obtain ⟨x,hx⟩ := C.represented hb
  obtain ⟨t,few,cover⟩ := h x
  rw [hx] at cover
  have mb := C.part_meas hb
  let diff := fun x => score μ B Y (blank _) x - clipped μ Y C q x
  have it : Integrable diff μ := (score_integrable μ B Y (blank _)).sub ((clipped_known μ Y C q).integrable μ)
  have one (U : Set Ω) (hu : U ∈ Y.parts) :
      (∫ x in B ∩ U, diff x ∂μ) ≤ μ.real B * (if U ∈ t then 1/(q:ℝ) else 0) / Real.log 2 := by
    let d := bits (μ.real (B ∩ U)) - bits (μ.real B)
    have e : EqOn diff (fun _ => d - clip q d) (B ∩ U) := by
      intro y hy
      simp only [diff,clipped,score,pointCost,pair,blank_at,inter_univ,univ_inter,
        C.eq_of_mem hb hy.1,Y.eq_of_mem hu hy.2,d]
    rw [setIntegral_congr_fun (mb.inter (Y.part_meas hu)) e,setIntegral_const,smul_eq_mul]
    rcases (show 0 ≤ μ.real (B ∩ U) from measureReal_nonneg).eq_or_lt with dead|pos
    · rw [←dead,zero_mul]
      apply div_nonneg _ log_two_pos.le
      exact mul_nonneg measureReal_nonneg (by split <;> positivity)
    obtain ⟨y,hy⟩ : (B ∩ U).Nonempty := by
      by_contra! empty
      rw [empty,measureReal_empty] at pos
      exact lt_irrefl _ pos
    have ok : U ∈ t := by rw [←Y.eq_of_mem hu hy.2]; exact cover y hy.1
    rw [if_pos ok]
    exact overpay live pos (measureReal_mono inter_subset_left)
  have all := Finset.sum_le_sum one
  rw [←Y.integral_sum μ mb it,←Finset.sum_div,←Finset.mul_sum] at all
  have bound := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (uniform_mass live Y.parts few) (show 0 ≤ μ.real B from measureReal_nonneg)) log_two_pos.le
  rw [mul_one] at bound
  unfold diff at all
  rw [integral_sub (score_integrable μ B Y (blank _)).integrableOn
    ((clipped_known μ Y C q).integrable μ).integrableOn] at all
  exact sub_le_iff_le_add'.mp (all.trans bound)

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! Expected capped costs on a retained set are bounded above by
the retained entropy plus the total divergence of the refinement. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}

theorem price_mono (mS : MeasurableSet S) (fine : F.refines C) (read : F.refines Y) :
    Forecast.price μ Y C S ≤ Forecast.price μ F C S := by
  rw [price_add μ S (fine.pair read) (C.fst Y)]
  have same : C.pair (C.pair Y) = C.pair Y := by
    rw [Cells.pair_comm C (C.pair Y),absorbed (C.fst Y)]
  have eq : Forecast.price μ (C.pair Y) C S = Forecast.price μ Y C S := by
    simp only [Forecast.price,entropy,score,same]
  rw [eq]
  exact le_add_of_nonneg_left (price_nn μ _ _ mS)

theorem clipped_le (mS : MeasurableSet S) (fine : F.refines C) (read : F.refines Y)
    (q : ℕ) :
    (∫ x in S, clipped μ Y C q x ∂μ) ≤ entropy μ S Y C + Forecast.price μ F C S := by
  have le : ∀ᵐ x ∂μ, clipped μ Y C q x ≤ score μ univ Y C x := by
    filter_upwards [score_nonnegative μ Y C] with x nn
    exact (min_le_left _ _).trans_eq (max_eq_right nn)
  have pay := integral_mono_ae (μ := μ.restrict S) ((clipped_known μ Y C q).integrable μ).integrableOn
    (score_integrable μ univ Y C).integrableOn (ae_restrict_of_ae le)
  have rest := price_mono μ mS fine read
  rw [Forecast.price] at rest
  linarith only [rest,pay]

def factor (q : ℕ) := 1 + 2*(cap q)^2*Real.log 2

theorem factor_pos (q : ℕ) : 0 < factor q :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by positivity) log_two_pos.le)

theorem forecast_le (mS : MeasurableSet S) (fine : F.refines C) (read : F.refines Y)
    (q : ℕ) :
    (∫ x in S, forecast μ C (clipped μ Y C q) x ∂μ) ≤ entropy μ S Y C +
      μ.real S + factor q * Forecast.price μ F C S := by
  have h := tilted μ (cap_one q) mS ((clipped_known μ Y C q).mono (fine.pair read))
    (fun _ => clip_bound q _) C
  unfold factor
  linarith only [h,clipped_le μ mS fine read q]

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! A uniform row-wise lower entropy estimate survives restriction.
The common prediction error is fixed before the observation is chosen. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}
variable {e : Ω → ℝ} {a : ℝ}

def guaranteed (C Y : Cells Ω) (a : ℝ) (e : Ω → ℝ) :=
  ∀ x, μ.real (C.atPoint x) * (a - e x) ≤ entropy μ (C.atPoint x) Y (blank _)

theorem lower (bound : guaranteed μ C Y a e) (few : Lists Y C q) (pos : 0 < q) :
    ∀ᵐ x ∂μ, a - 1/Real.log 2 ≤ forecast μ C (clipped μ Y C q) x + e x := by
  filter_upwards [Angles.live_ae μ C] with x live
  have hx : C.atPoint x ∈ C.parts := C.finite.mem_toFinset.mpr (mem_range_self x)
  have h := (bound x).trans (clipped_row μ few pos hx)
  rw [←weighted] at h
  unfold Forecast.forecast
  apply le_of_mul_le_mul_left _ live
  rw [mul_sub,←mul_div_assoc,mul_one]
  linarith only [h]

def toll : ℝ := 1 + 1/Real.log 2

theorem step (mS : MeasurableSet S) (fine : F.refines C) (read : F.refines Y)
    (bound : guaranteed μ C Y a e) (err : C.Known e) (few : Lists Y C q) (pos : 0 < q) :
    μ.real S * (a-toll) ≤ entropy μ S Y C + (∫ x in S, e x ∂μ) +
      factor q * Forecast.price μ F C S := by
  have it := ((Forecast.known μ C (clipped μ Y C q)).integrable μ).integrableOn (s := S)
  have ie := (err.integrable μ).integrableOn (s := S)
  have h := integral_mono_ae (μ := μ.restrict S) (integrable_const _)
    (it.add ie) (ae_restrict_of_ae (lower μ bound few pos))
  simp only [Pi.add_apply] at h
  rw [setIntegral_const,smul_eq_mul,integral_add it ie] at h
  unfold toll
  linarith only [h,forecast_le μ mS fine read q]

theorem budget (C : Cells Ω) (it : Integrable e μ) :
    (∫ x, forecast μ C e x ∂μ) = ∫ x, e x ∂μ := by
  have h (B : Set Ω) (hb : B ∈ C.parts) :
      (∫ x in univ ∩ B, forecast μ C e x ∂μ) = ∫ x in univ ∩ B, e x ∂μ := by
    rw [univ_inter,mean_forecast μ (C.part_meas hb) hb Subset.rfl,weighted]
  have le := Finset.sum_congr rfl h
  rwa [←C.integral_sum μ MeasurableSet.univ ((Forecast.known μ C e).integrable μ),
    ←C.integral_sum μ MeasurableSet.univ it,setIntegral_univ,setIntegral_univ] at le

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! Conditioning on an event of relative mass at least 2^(-t)
costs at most t bits in total, at arbitrary refinement depth. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}

theorem conditioning (mS : MeasurableSet S) (hb : B ∈ C.parts) (sub : S ⊆ B)
    {t : ℝ} (paid : tolerance t * μ.real B < μ.real S) (F : Cells Ω) :
    Forecast.price μ F C S ≤ μ.real S * t := by
  have live := (mul_nonneg (tolerance_pos _).le measureReal_nonneg).trans_lt paid
  have big := live.trans_le (measureReal_mono sub)
  have le := Angles.bits_mono (mul_pos (tolerance_pos t) big) paid.le
  rw [Angles.bits_shift _ big] at le
  have score_bound : ∀ᵐ x ∂μ.restrict S,
      score μ univ F C x - score μ S F C x ≤ t := by
    filter_upwards [ae_restrict_mem mS,Angles.live_ae (μ.restrict S) (C.pair F)] with x hx h
    rw [measureReal_restrict_apply ((C.pair F).meas x),inter_comm] at h
    have cost := Angles.bits_mono h (measureReal_mono inter_subset_right)
    simp only [score,pointCost,univ_inter,C.eq_of_mem hb (sub hx),inter_eq_left.mpr sub]
    linarith only [le,cost]
  have ok := integral_mono_ae ((score_integrable μ univ F C).integrableOn.sub
    (score_integrable μ S F C).integrableOn) (integrable_const t) score_bound
  simp only [Pi.sub_apply] at ok
  rw [integral_sub (score_integrable μ univ F C).integrableOn
    (score_integrable μ S F C).integrableOn,setIntegral_const,smul_eq_mul] at ok
  exact ok

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! Telescope both the gain in projected entropy and the divergence
paid by a fixed subevent. The projected labels need not be nested. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}
variable {P X : ℕ → Cells Ω} {e : ℕ → Ω → ℝ} {a b : ℝ}

structure Chain (P X : ℕ → Cells Ω) (e : ℕ → Ω → ℝ) (q : ℕ) (a b : ℝ) : Prop where
  positive : 0 < q
  next : ∀ i, (P (i+1)).refines (P i)
  read : ∀ i, (P i).refines (X i)
  known : ∀ i, (P i).Known (e i)
  few : ∀ i, Lists (X (i+1)) (P i) q
  localBound : ∀ i, guaranteed μ (P i) (X (i+1)) a (e i)
  back : ∀ i S, MeasurableSet S → entropy μ S (X i) (X (i+1)) ≤ μ.real S * b

theorem Chain.gain (h : Chain μ P X e q a b) (mS : MeasurableSet S) (i : ℕ) :
    μ.real S * (a-toll-b) ≤
      entropy μ S (X (i+1)) (blank _) - entropy μ S (X i) (blank _) +
      (∫ x in S, e i x ∂μ) + factor q * Forecast.price μ (P (i+1)) (P i) S := by
  have pay := step μ mS (h.next i) (h.read (i+1)) (h.localBound i)
    (h.known i) (h.few i) h.positive
  have swap := balance μ S (X i) (blank _) (X (i+1))
  rw [pair_unit,pair_unit] at swap
  linarith only [pay,swap,h.back i S mS,entropy_mono μ mS (X (i+1)) (h.read i)]

def total (e : ℕ → Ω → ℝ) (N : ℕ) (x : Ω) := ∑ i ∈ Finset.range N, e i x

theorem Chain.account (h : Chain μ P X e q a b) (mS : MeasurableSet S) (N : ℕ) :
    μ.real S * (N * (a-toll-b)) ≤ entropy μ S (X N) (blank _) +
      (∫ x in S, total e N x ∂μ) + factor q * Forecast.price μ (P N) (P 0) S := by
  have initial (i : ℕ) : (P i).refines (P 0) := by
    induction i with
    | zero => exact fun _ => Subset.rfl
    | succ i ih => exact (h.next i).trans ih
  induction N with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,total,Finset.range_zero,Finset.sum_empty,
      integral_zero,add_zero]
    exact add_nonneg (entropy_nonneg μ mS _ _) (mul_nonneg (factor_pos _).le (price_nn μ _ _ mS))
  | succ N ih =>
    have it : Integrable (total e N) μ :=
      integrable_finset_sum _ (fun i _ => (h.known i).integrable μ)
    have eq : (∫ x in S, total e (N+1) x ∂μ) =
        (∫ x in S, total e N x ∂μ) + ∫ x in S, e N x ∂μ := by
      simp only [total,Finset.sum_range_succ]
      exact integral_add it.integrableOn ((h.known N).integrable μ).integrableOn
    rw [eq,Nat.cast_succ,price_add μ S (h.next N) (initial N)]
    linarith only [ih,h.gain μ mS N]

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! The only common restriction is a Markov bound on accumulated
predictable errors. It is decided by the final prefix. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}
variable {P : ℕ → Cells Ω} {e : ℕ → Ω → ℝ} {N : ℕ} {d η : ℝ}

def common (e : ℕ → Ω → ℝ) (N : ℕ) (d : ℝ) := {x | total e N x ≤ d}

theorem total_known (nest : ∀ i, (P (i+1)).refines (P i))
    (known : ∀ i, (P i).Known (e i)) (N : ℕ) : (P N).Known (total e N) := by
  induction N with
  | zero =>
    intro x y _
    simp only [total,Finset.range_zero,Finset.sum_empty]
  | succ N ih =>
    intro x y hy
    simp only [total,Finset.sum_range_succ]
    exact congrArg₂ (· + ·) (ih x y (nest N x hy)) (known N x y (nest N x hy))

theorem recorded (kn : (P N).Known (total e N)) (d : ℝ) :
    Forecast.fixed (P N) (common e N d) := by
  intro x hx y hy
  rw [common,mem_setOf_eq,kn x y hy]
  exact hx

theorem retained (kn : C.Known (total e N))
    (nn : ∀ i x, 0 ≤ e i x) (cheap : (∫ x, total e N x ∂μ) ≤ η*d) (pd : 0 < d) :
    μ.real (common e N d)ᶜ ≤ η := by
  let E := (common e N d)ᶜ
  have mE : MeasurableSet E := (measurableSet_le kn.measurable measurable_const).compl
  have it := kn.integrable μ
  have low (x) (hx : x ∈ E) : d ≤ total e N x := (lt_of_not_ge (show ¬ total e N x ≤ d from hx)).le
  have bound := setIntegral_mono_on (integrable_const d) it.integrableOn mE low
  rw [setIntegral_const,smul_eq_mul] at bound
  have nonneg : ∀ᵐ x ∂μ, 0 ≤ total e N x := ae_of_all _ fun x =>
    Finset.sum_nonneg fun i _ => nn i x
  have upper := setIntegral_le_integral it nonneg (s := E)
  exact le_of_mul_le_mul_right (bound.trans (upper.trans cheap)) pd

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! On any one root, an arbitrary subset of the heavy cells has
low entropy even after the common deletions. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}

omit [IsFiniteMeasure μ] in
theorem root_entropy (hb : B ∈ C.parts) (sub : S ⊆ B) (mS : MeasurableSet S) (Y : Cells Ω) :
    entropy μ S Y (blank _) = entropy μ S Y C := by
  unfold entropy
  refine setIntegral_congr_fun mS fun x hx => ?_
  simp only [score,pointCost,pair,blank_at,inter_univ,univ_inter,←inter_assoc,
    C.eq_of_mem hb (sub hx),inter_eq_left.mpr sub]

theorem heavy_entropy (hb : B ∈ C.parts) (sub : S ⊆ B) (mS : MeasurableSet S)
    {t : ℝ} (heavy : S ⊆ Angles.heavy μ Y C t) :
    entropy μ S Y (blank _) ≤ μ.real S * t := by
  rw [root_entropy μ hb sub mS]
  refine (predict μ mS MeasurableSet.univ (subset_univ S) Y (fun _ => Subset.rfl)).trans ?_
  have le (x) (hx : x ∈ S) : score μ univ Y C x ≤ t := by
    have h : tolerance t * μ.real (C.atPoint x) < μ.real ((C.pair Y).atPoint x) := heavy hx
    have pos := (mul_nonneg (tolerance_pos t).le measureReal_nonneg).trans_lt h
    have alive := pos.trans_le (measureReal_mono (C.fst Y x))
    simp only [score,pointCost,univ_inter]
    rw [sub_le_iff_le_add,←Angles.bits_shift _ alive]
    exact Angles.bits_mono (mul_pos (tolerance_pos t) alive) h.le
  have a := setIntegral_mono_on (score_integrable μ univ Y C).integrableOn
    (integrable_const t).integrableOn mS le
  rwa [setIntegral_const,smul_eq_mul] at a

theorem light_mass (hb : B ∈ C.parts) {t : ℝ} (Y : Cells Ω) (x : Ω) :
    μ.real ((B ∩ (Angles.heavy μ Y C t)ᶜ) ∩ Y.atPoint x) ≤ tolerance t * μ.real B := by
  rcases ((B ∩ (Angles.heavy μ Y C t)ᶜ) ∩ Y.atPoint x).eq_empty_or_nonempty with e|⟨y,hy⟩
  · rw [e,measureReal_empty]
    exact mul_nonneg (tolerance_pos t).le measureReal_nonneg
  have h : μ.real ((C.pair Y).atPoint y) ≤ tolerance t * μ.real (C.atPoint y) :=
    not_lt.mp hy.1.2
  simp only [pair,C.eq_of_mem hb hy.1.1,Y.stable hy.2] at h
  exact (measureReal_mono (inter_subset_inter inter_subset_left Subset.rfl)).trans h

end Excision
end CutOverlaps.Dictionary.MetricCode
end

/-! Conditional small-cell bounds with a single direction-independent
exception and one exponentially small, direction-dependent exception.
The only cost of restricting a law is the logarithm of its mass. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Excision
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y C F : Cells Ω} {B S H : Set Ω} {q : ℕ}
variable {P X : ℕ → Cells Ω} {e : ℕ → Ω → ℝ} {a b d t u : ℝ} {N : ℕ}

theorem Chain.delete (h : Chain μ P X e q a b) (hb : B ∈ (P 0).parts)
    (gap : t + d + factor q * u < N * (a-toll-b)) :
    μ.real (B ∩ common e N d ∩ Angles.heavy μ (X N) (P 0) t) ≤ tolerance u * μ.real B := by
  let S := B ∩ common e N d ∩ Angles.heavy μ (X N) (P 0) t
  have kn := total_known h.next h.known N
  have mS : MeasurableSet S := (((P 0).part_meas hb).inter
    (recorded kn d).meas).inter (Angles.heavy_measurable _ _ _ _)
  have sub : S ⊆ B := fun _ hx => hx.1.1
  by_contra! paid
  have cost := conditioning μ mS hb sub paid (P N)
  have low := h.account μ mS N
  have upper := heavy_entropy μ hb sub mS
    (show S ⊆ Angles.heavy μ (X N) (P 0) t from inter_subset_right)
  have avg := setIntegral_mono_on (kn.integrable μ).integrableOn
    (integrable_const d) mS (show ∀ x ∈ S, total e N x ≤ d from fun _ hx => hx.1.2)
  rw [setIntegral_const,smul_eq_mul] at avg
  have live : 0 < μ.real S := (mul_nonneg (tolerance_pos _).le measureReal_nonneg).trans_lt paid
  linarith only [low,upper,avg,mul_le_mul_of_nonneg_left cost (factor_pos q).le,
    mul_lt_mul_of_pos_left gap live]

theorem Chain.remove (h : Chain μ P X e q a b)
    (gap : t + d + factor q * u < N * (a-toll-b)) :
    ∃ E, Forecast.fixed (P N) E ∧ ∀ B ∈ (P 0).parts,
      μ.real (B ∩ common e N d ∩ E) ≤ tolerance u * μ.real B ∧
      ∀ x, μ.real ((B ∩ Eᶜ) ∩ (X N).atPoint x) ≤ tolerance t * μ.real B := by
  have past (i : ℕ) : (P i).refines (P 0) := by
    induction i with
    | zero => exact fun _ => Subset.rfl
    | succ i ih => exact (h.next i).trans ih
  let E := Angles.heavy μ (X N) (P 0) t
  have fixed : Forecast.fixed ((P 0).pair (X N)) E := Angles.heavy_contains
  refine ⟨E,fixed.mono ((past N).pair (h.read N)),fun _ hb => ?_⟩
  exact ⟨h.delete μ hb gap,light_mass μ hb (X N)⟩

end Excision
end CutOverlaps.Dictionary.MetricCode
end
