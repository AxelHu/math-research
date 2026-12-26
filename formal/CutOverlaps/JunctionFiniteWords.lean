import CutOverlaps.JunctionFibres

/-! Report of a block of actual countable letters. A block under
event conditioning can still be charged to the original one-letter
information, with no bounded-alphabet hypothesis. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

variable [Countable A] [MeasurableSingletonClass A]

def reading (A : Type*) [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] (n : ℕ) :
    Report (Path A) (List A) := ⟨chunk n,fun w => chunk_m n (· = w)⟩

namespace WordInfo
open Report Drift

variable {ν : Measure (Path A)} [IsProbabilityMeasure ν]

theorem empty_info (ν : Measure (Path A)) [IsProbabilityMeasure ν] :
    info ν (reading A 0) = fun _ => 0 := by
  funext x
  simp [info,mass,Report.fibre,reading,chunk,bits]

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem last (n : ℕ) (x : Path A) :
    chunk (n+1) x = chunk n x ++ [((shift (1:ℤ))^[n] x) 0] := by
  rw [chunk_add,chunk_one,shift_iterate,mul_one]

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem first (n : ℕ) (x : Path A) :
    chunk (n+1) x = x 0 :: chunk n (shift 1 x) := by
  rw [Nat.add_comm,chunk_add,chunk_one,Nat.cast_one]
  rfl

theorem length_cost (a : ℕ → ℝ)
    (hi : ∀ i : ℕ, FiniteCost ν ((letter A).pull (measurable_shift (i:ℤ))))
    (hc : ∀ i : ℕ, H ν ((letter A).pull (measurable_shift (i:ℤ))) ≤ a i) (n : ℕ) :
    FiniteCost ν (reading A n) ∧ H ν (reading A n) ≤ ∑ i ∈ Finset.range n, a i := by
  induction n with
  | zero => simp [FiniteCost,H,empty_info]
  | succ n ih =>
    have r := combined ih.1 (hi n)
    rw [Finset.sum_range_succ]
    have e (x y : Path A) (u : ((reading A n).pair
        ((letter A).pull (measurable_shift (n:ℤ)))) y =
      ((reading A n).pair ((letter A).pull (measurable_shift (n:ℤ)))) x) :
        reading A (n+1) y = reading A (n+1) x := by
      have z : (chunk n y,shift n y 0) = (chunk n x,shift n x 0) := u
      change chunk _ _ = chunk _ _
      rw [last,last,shift_iterate,mul_one,(Prod.mk.inj z).1,(Prod.mk.inj z).2]
    have f := finer r.1 (ae_of_all _ fun x => ae_of_all _ (e x))
    exact ⟨f.1,f.2.trans (r.2.trans (add_le_add ih.2 (hc _)))⟩

theorem finite (c : FiniteCost p.μ (letter A)) (n : ℕ) : FiniteCost p.μ (reading A n) :=
  (length_cost (fun _ => H p.μ (letter A)) (fun i => cost_pull (p.moves i) c)
    (fun i => (h_pull (p.moves i) (letter A)).le) n).1

theorem charge {B : Set (Path A)} (m : MeasurableSet B) (live : p.μ B ≠ 0)
    (c : FiniteCost p.μ (letter A)) (n : ℕ) :
    H (ProbabilityTheory.cond p.μ B) (reading A n) ≤
    ∫ x, Drift.total (shift 1) (info p.μ (letter A)) n x ∂ProbabilityTheory.cond p.μ B := by
  let ξ := ProbabilityTheory.cond p.μ B
  haveI : IsProbabilityMeasure ξ := ProbabilityTheory.cond_isProbabilityMeasure live
  have price (i : ℕ) := price_event m live (cost_pull (p.moves i) c)
  have it (i : ℕ) : Integrable (fun x => info p.μ (letter A) ((shift 1)^[i] x)) ξ :=
    ((p.erg.toMeasurePreserving.iterate i).integrable_comp_of_integrable
      (show Integrable _ _ from c)).restrict.smul_measure (ENNReal.inv_ne_top.mpr live)
  unfold Drift.total
  rw [integral_finset_sum _ (fun i _ => it i)]
  refine (length_cost (ν := ξ) (fun i => ∫ x, info p.μ (letter A) ((shift 1)^[i] x) ∂ξ)
    (fun i => (price i).1) ?_ n).2
  intro i
  simpa only [info_pull (p.moves i),shift_iterate,mul_one] using (price i).2

end WordInfo

end CutOverlaps.History.Junction
end

/-! The mean excess of conditional over unconditional surprise
is bounded uniformly over all reports, even on a selected event. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

def comparison (x : Ω) := Report.mass μ R (R x) / (K.probability R x).toReal

omit [IsProbabilityMeasure μ] [Countable I] in
theorem comparison_nn (x : Ω) : 0 ≤ K.comparison R x :=
  div_nonneg (Report.nn _ _ _) ENNReal.toReal_nonneg

theorem comparison_mean : Integrable (K.comparison R) μ ∧
    (∫ x, K.comparison R x ∂μ) ≤ 1 := by
  have m : Measurable (K.comparison R) :=
    (R.measurable (Report.mass μ R)).div (K.probability_m R).ennreal_toReal
  have e := K.aggregate m (measurable_const (a := (1:ℝ))) (K.comparison_nn R)
    (fun _ => zero_le_one) (integrable_const _)
  rw [integral_const,probReal_univ,one_smul] at e
  apply e
  filter_upwards [K.fibre] with x hx
  have q := Report.ratio_estimate (K.row x) R (Report.nn μ R)
    (Report.total μ R).summable 1 (Report.total μ R).tsum_eq.le
  have ez : K.comparison R =ᵐ[K.row x] Report.ratio (K.row x) R (Report.mass μ R) := by
    filter_upwards [hx] with y hy
    rw [comparison,probability,K.fixed hy]
    rfl
  refine ⟨q.1.congr ez.symm,integrable_const _,?_⟩
  rw [integral_congr_ae ez,integral_const,probReal_univ,one_smul]
  exact q.2

theorem budget (c : Report.FiniteCost μ R) (B : Set Ω) :
    (∫ x in B, K.surprise R x ∂μ) ≤ (∫ x in B, Report.info μ R x ∂μ) + 1 / Real.log 2 := by
  obtain ⟨it,pr⟩ := K.comparison_mean R
  have e : ∀ᵐ x ∂μ, K.surprise R x ≤ Report.info μ R x +
      K.comparison R x / Real.log 2 := by
    filter_upwards [K.positive R,Report.live μ R] with x px lx
    exact (Report.compare px lx).trans (add_le_add le_rfl
      (div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) log_two_pos.le))
  have im : Integrable (Report.info μ R) μ := c
  refine (integral_mono_ae (K.cost R c).1.restrict (im.restrict.add (it.restrict.div_const _))
    (ae_restrict_of_ae e)).trans ?_
  rw [integral_add' im.restrict (it.restrict.div_const _),integral_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    ((setIntegral_le_integral it (Eventually.of_forall (K.comparison_nn R))).trans pr)
      log_two_pos.le)

end Conditional

end CutOverlaps.History.Junction
end

/-! Small-probability events have sublinear information cost.
The argument charges each letter at its own marginal probability,
then uses only the first-moment ergodic theorem. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

variable [Countable A] [MeasurableSingletonClass A]

namespace WordInfo
open Report Average

variable (c : FiniteCost p.μ (letter A))
include c

theorem weighted {B : Set (Path A)} (m : MeasurableSet B) (n : ℕ) :
    p.μ.real B * H (ProbabilityTheory.cond p.μ B) (reading A n) ≤
      ∫ x in B, Drift.total (shift 1) (info p.μ (letter A)) n x ∂p.μ := by
  by_cases e : p.μ B = 0
  · simp [Measure.restrict_eq_zero.mpr e,Measure.real_def,e]
  have pos : 0 < p.μ.real B := ENNReal.toReal_pos e (measure_ne_top _ _)
  have h := charge m e c n
  unfold ProbabilityTheory.cond at h ⊢
  rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul] at h
  exact (le_inv_mul_iff₀ pos).mp h

theorem event {B : Set (Path A)} (m : MeasurableSet B) (n : ℕ) :
    (∫ x in B, info p.μ (reading A n) x ∂p.μ) ≤
      (∫ x in B, Drift.total (shift 1) (info p.μ (letter A)) n x ∂p.μ) + 1 / Real.log 2 := by
  have e : p.μ.real B * bits (p.μ.real B) ≤ 1 / Real.log 2 := by
    rcases (measureReal_nonneg (μ := p.μ) (s := B)).eq_or_lt with h|h
    · rw [←h,zero_mul]
      exact div_nonneg zero_le_one log_two_pos.le
    have u := compare h one_pos
    rw [show bits 1 = 0 by simp [bits],zero_add] at u
    apply (mul_le_mul_of_nonneg_left u h.le).trans
    rw [←mul_div_assoc,mul_sub,mul_div_cancel₀ _ h.ne',mul_one]
    exact div_le_div_of_nonneg_right (sub_le_self _ h.le) log_two_pos.le
  apply (adjust_all m (finite c n)).trans
  rw [mul_add]
  exact add_le_add (weighted c m n) e

omit c [Countable A] [MeasurableSingletonClass A] in
theorem rare_total {f : Path A → ℝ} (m : Measurable f) (i : Integrable f p.μ)
    (nn : ∀ x, 0 ≤ f x) {B : ℕ → Set (Path A)}
    (small : Tendsto (fun n => p.μ.real (B n)) atTop (𝓝 0)) :
    Tendsto (fun n => (∫ x in B n, Drift.total (shift 1) f n x ∂p.μ) / n)
      atTop (𝓝 0) := by
  let a := ∫ x, f x ∂p.μ
  have lim := (mean p.erg m i nn).add (small.mul_const a)
  rw [zero_mul,add_zero] at lim
  refine squeeze_zero (fun _ => div_nonneg (integral_nonneg
    (fun _ => Finset.sum_nonneg fun _ _ => nn _)) (Nat.cast_nonneg _)) (fun n => ?_) lim
  have ia : Integrable (fun x => |avg (shift 1) f n x - a|) p.μ :=
    ((int_avg p.erg.toMeasurePreserving i n).sub (integrable_const a)).abs
  have le : ∀ x, avg (shift 1) f n x ≤ |avg (shift 1) f n x - a| + a :=
    fun x => sub_le_iff_le_add.mp (le_abs_self _)
  rw [←integral_div]
  refine (integral_mono (int_avg p.erg.toMeasurePreserving i n).restrict
    (ia.restrict.add (integrable_const a)) le).trans ?_
  rw [integral_add' ia.restrict (integrable_const _),setIntegral_const,smul_eq_mul]
  exact add_le_add (setIntegral_le_integral ia (Eventually.of_forall fun _ => abs_nonneg _))
    le_rfl

end WordInfo

end CutOverlaps.History.Junction
end

/-! Information is monotone under refinement of the conditioning
variable. An almost-sure refinement on the observed rows suffices. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

theorem refine (c : Report.FiniteCost μ R)
    (e : ∀ᵐ x ∂μ, ∀ᵐ y ∂K.row x, V y = V x) : K.entropy R ≤ L.entropy R := by
  have il := (L.cost R c).1
  refine (K.aggregate (K.surprise_m R) (L.surprise_m R) (K.surprise_nn R)
    (L.surprise_nn R) il ?_).2
  filter_upwards [K.row_int (L.surprise_m R) (L.surprise_nn R) il,K.fibre,
    K.row_ae (L.positive R),e] with x it here hx ex
  have a : K.surprise R =ᵐ[K.row x] Report.info (K.row x) R := by
    filter_upwards [here] with y hy
    rw [surprise,probability,K.fixed hy]
    rfl
  have z : ∀ᵐ y ∂K.row x, 0 < Report.mass (L.row x) R (R y) ∧
      bits (Report.mass (L.row x) R (R y)) = L.surprise R y := by
    filter_upwards [hx,ex] with y hy ey
    rw [surprise,probability,L.fixed ey]
    rw [probability,L.fixed ey] at hy
    exact ⟨hy,rfl⟩
  have h := Report.predict (μ := K.row x) (X := R) (Report.nn (L.row x) R)
    (Report.total (L.row x) R) it z
  exact ⟨Integrable.congr h.1 a.symm,it,(integral_congr_ae a).trans_le h.2⟩

variable [MeasurableSpace.CountablyGenerated Ω] [Countable J] (T : Report Ω J)

omit [Countable I] in
theorem chain_row
    (e : ∀ x y, V x = V y ↔ U x = U y ∧ T x = T y) :
    ∀ᵐ x ∂μ, K.probability (R.pair T) x =
      K.probability T x * L.probability R x := by
  have s := K.update L (a := T.read) T.fibre_m e
  filter_upwards [s] with x hx
  have a : (R.pair T).fibre (R.pair T x) = R.fibre (R x) ∩ T.fibre (T x) := by
    ext y
    simp [Report.pair,Report.fibre]
  rw [probability,a,←Measure.restrict_apply (R.fibre_m _)]
  change ((K.row x).restrict {y | T y = T x}) (R.fibre (R x)) = _
  rw [hx,Measure.smul_apply,smul_eq_mul]
  rfl

theorem chain (c : Report.FiniteCost μ R) (t : Report.FiniteCost μ T)
    (e : ∀ x y, V x = V y ↔ U x = U y ∧ T x = T y) :
    K.entropy (R.pair T) = K.entropy T + L.entropy R := by
  unfold entropy
  rw [←integral_add (K.cost T t).1 (L.cost R c).1]
  apply integral_congr_ae
  filter_upwards [K.chain_row L R T e,K.positive T,L.positive R] with x hx px qx
  rw [surprise,hx,ENNReal.toReal_mul,Report.bits_mul px qx]
  rfl

end Conditional

end CutOverlaps.History.Junction
end

/-! Uniform integrability over all observations of a fixed block.
This includes conditioning on an exact real-valued point. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

variable [Countable A] [MeasurableSingletonClass A]

namespace WordInfo
open Report Average

variable (c : FiniteCost p.μ (letter A)) {B : ℕ → Set (Path A)}
    (m : ∀ n, MeasurableSet (B n))
    (small : Tendsto (fun n => p.μ.real (B n)) atTop (𝓝 0))
include c m small

theorem discard : Tendsto (fun n =>
    (p.μ.real (B n) * H (ProbabilityTheory.cond p.μ (B n)) (reading A n)) / n)
      atTop (𝓝 0) := by
  have l := rare_total (info_m p.μ (letter A)) c
    (fun _ => bits_nn p.μ (letter A) _) small
  refine squeeze_zero (fun n => ?_) (fun n =>
    div_le_div_of_nonneg_right (weighted c (m n) n) (Nat.cast_nonneg _)) l
  by_cases e : p.μ (B n) = 0
  · simp [Measure.real_def,e]
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond p.μ (B n)) :=
    ProbabilityTheory.cond_isProbabilityMeasure e
  exact div_nonneg (mul_nonneg measureReal_nonneg
    (integral_nonneg (fun _ => bits_nn _ _ _))) (Nat.cast_nonneg _)

theorem rare_info : Tendsto (fun n =>
    (∫ x in B n, info p.μ (reading A n) x ∂p.μ) / n) atTop (𝓝 0) := by
  have l := (rare_total (info_m p.μ (letter A)) c
    (fun _ => bits_nn p.μ (letter A) _) small).add
    ((tendsto_const_nhds (x := 1 / Real.log 2)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at l
  apply squeeze_zero (fun _ => div_nonneg
    (integral_nonneg (fun _ => bits_nn _ _ _)) (Nat.cast_nonneg _)) _ l
  intro n
  rw [←add_div]
  exact div_le_div_of_nonneg_right (event c (m n) n) (Nat.cast_nonneg _)

theorem rare_surprise {X : Type*} {U : ℕ → Path A → X} (K : ∀ n, Conditional p.μ (U n)) :
    Tendsto (fun n => (∫ x in B n, (K n).surprise (reading A n) x ∂p.μ) / n)
      atTop (𝓝 0) := by
  have l := (rare_info c m small).add ((tendsto_const_nhds (x := 1 / Real.log 2)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at l
  apply squeeze_zero (fun _ => div_nonneg
    (integral_nonneg ((K _).surprise_nn _)) (Nat.cast_nonneg _)) _ l
  intro n
  rw [←add_div]
  exact div_le_div_of_nonneg_right ((K n).budget _ (finite c n) _) (Nat.cast_nonneg _)

end WordInfo

end CutOverlaps.History.Junction
end

/-! A direct bound for the event on which a second distribution
saves more than a fixed code length. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

def plain (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Conditional μ (fun _ => ()) where
  row := ProbabilityTheory.Kernel.const Ω μ
  fixed := fun _ => rfl
  fibre := ae_of_all _ fun _ => ae_of_all _ fun _ => rfl
  total := by
    intro f _
    simp

omit [Countable I] in
theorem plain_entropy : (plain μ).entropy R = Report.H μ R := rfl

def saving (k : ℕ) := {x | K.probability R x ≤ dyad k * L.probability R x}

omit [IsProbabilityMeasure μ] in
theorem saving_m (k : ℕ) : MeasurableSet (K.saving L R k) :=
  measurableSet_le (K.probability_m R) (measurable_const.mul (L.probability_m R))

omit [IsProbabilityMeasure μ] [Countable I] in
theorem paid_outside {x : Ω} {k : ℕ} (p : 0 < (L.probability R x).toReal)
    (l : x ∉ K.saving L R k) : K.surprise R x ≤ L.surprise R x + k := by
  change ¬ K.probability R x ≤ dyad k * L.probability R x at l
  have lim := (not_le.mp l).le
  have e := ENNReal.toReal_mono (show K.probability R x ≠ ∞ from measure_ne_top _ _) lim
  rw [ENNReal.toReal_mul,dyad_real] at e
  have t := Report.bits_le (mul_pos (Components.tolerance_pos k) p) e
  rw [Report.bits_mul (Components.tolerance_pos _) p,Angles.bits_tolerance,add_comm] at t
  exact t

omit [IsProbabilityMeasure μ] in
theorem rare_bound (ν ξ : Measure Ω) [IsProbabilityMeasure ξ] (k : ℕ) :
    ν {x | ν (R.fibre (R x)) ≤ dyad k * ξ (R.fibre (R x))} ≤ dyad k := by
  let B := {x | ν (R.fibre (R x)) ≤ dyad k * ξ (R.fibre (R x))}
  have le (i : I) : ν (B ∩ R.fibre i) ≤ dyad k * ξ (R.fibre i) := by
    rcases (B ∩ R.fibre i).eq_empty_or_nonempty with z|⟨x,hx,ix⟩
    · rw [z,measure_empty]
      exact bot_le
    have a : ν (R.fibre (R x)) ≤ dyad k * ξ (R.fibre (R x)) := hx
    rw [show R x = i from ix] at a
    exact (measure_mono inter_subset_right).trans a
  have hs : ∑' i, ξ (R.fibre i) = 1 := by
    rw [←measure_iUnion R.separate R.fibre_m,R.cover,measure_univ]
  calc
    ν B = ν (⋃ i, B ∩ R.fibre i) := by rw [←inter_iUnion,R.cover,inter_univ]
    _ ≤ ∑' i, ν (B ∩ R.fibre i) := measure_iUnion_le _
    _ ≤ ∑' i, dyad k * ξ (R.fibre i) := ENNReal.tsum_le_tsum le
    _ = _ := by rw [ENNReal.tsum_mul_left,hs,mul_one]

end Conditional

end CutOverlaps.History.Junction
end

/-! Under a splice that retains the coarse observation and the
realized report from the same sample, the fine observation gives
a probability code independent of that report within a coarse row. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {Ω X Y I J : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Ω → X} {V : Ω → Y}

namespace Conditional
variable (K : Conditional μ U) (L : Conditional μ V)
variable [Countable I] (R : Report Ω I) [IsProbabilityMeasure μ]

theorem saving_small {a : Ω × Ω → Ω} (m : Measurable a)
    (keep : ∀ x y, U (a (x,y)) = U y) (keepR : ∀ x y, R (a (x,y)) = R y)
    (forget : ∀ x y z, U y = U z → V (a (x,y)) = V (a (x,z))) (k : ℕ) :
    ((μ.prod μ).map a) (K.saving L R k) ≤ dyad k := by
  have ms := K.saving_m L R k
  rw [Measure.map_apply m ms,Measure.prod_apply (m ms)]
  refine (lintegral_mono (g := fun _ => dyad k) ?_).trans (by simp)
  intro x
  dsimp only
  rw [K.total_event ((m ms).preimage (show Measurable (Prod.mk x : Ω → _) from
    measurable_prodMk_left))]
  refine (lintegral_mono_ae (g := fun _ => dyad k) ?_).trans (by simp)
  filter_upwards [K.fibre] with y hy
  refine le_trans (measure_mono_ae ?_) (rare_bound R (K.row y) (L.row (a (x,y))) k)
  filter_upwards [hy] with z hz
  change K.row (a (x,z)) (R.fibre (R (a (x,z)))) ≤
      dyad k * L.row (a (x,z)) (R.fibre (R (a (x,z)))) → _
  rw [K.fixed ((keep x z).trans hz),L.fixed (forget x z y hz),keepR]
  exact id

theorem saving_le (c : Report.FiniteCost μ R) (k : ℕ) :
    K.entropy R ≤ L.entropy R + k +
      ∫ x in K.saving L R k, K.surprise R x ∂μ := by
  let B := K.saving L R k
  have m : MeasurableSet B := K.saving_m L R k
  have ci := (K.cost R c).1
  have cl := (L.cost R c).1
  have h : ∀ᵐ x ∂μ.restrict Bᶜ, K.surprise R x ≤ L.surprise R x + k := by
    filter_upwards [ae_restrict_of_ae (L.positive R),ae_restrict_mem m.compl] with x hx ex
    exact K.paid_outside L R hx ex
  have a := integral_mono_ae ci.restrict (cl.restrict.add (integrable_const _)) h
  have b := a.trans (setIntegral_le_integral (cl.add (integrable_const _))
    (Eventually.of_forall fun x => add_nonneg (L.surprise_nn R x) (Nat.cast_nonneg _)))
  rw [integral_add' cl (integrable_const _),integral_const,probReal_univ,one_smul] at b
  unfold entropy
  rw [←integral_add_compl m ci,add_comm]
  exact add_le_add b le_rfl

end Conditional

end CutOverlaps.History.Junction
end

/-! Absolute continuity at the fixed reverse cut controls small
events uniformly at translated cuts by stationarity. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

namespace Law

theorem joint_back (p : Law A) (n : ℕ) :
    (joint p.μ 0).map (shift (-(n:ℤ))) = joint p.μ n := by
  let f := shift (-(n:ℤ)) (A := A)
  have e : f ∘ splice 0 = splice n ∘ Prod.map f f := by
    funext u j
    simp only [f,Function.comp_apply,shift,splice,Prod.map_fst,Prod.map_snd]
    split_ifs <;> first | rfl | omega
  have f_m : Measurable f := (p.moves_back n).measurable
  have f_eq : p.μ.map f = p.μ := (p.moves_back n).map_eq
  rw [joint,Measure.map_map f_m (measurable_splice _),e,
    ←Measure.map_map (measurable_splice _) (f_m.prodMap f_m),
    ←Measure.map_prod_map p.μ p.μ f_m f_m,f_eq]
  rfl

theorem transfer (p : Law A) (b k : ℕ → ℕ) (go : Tendsto k atTop atTop)
    {B : ℕ → Set (Path A)} (m : ∀ n, MeasurableSet (B n))
    (ind : ∀ n, joint p.μ (b n) (B n) ≤ Conditional.dyad (k n)) :
    Tendsto (fun n => p.μ.real (B n)) atTop (𝓝 0) := by
  let ξ := joint p.μ 0
  haveI : IsProbabilityMeasure ξ :=
    Measure.isProbabilityMeasure_map (measurable_splice 0).aemeasurable
  let D n := shift (-(b n:ℤ)) ⁻¹' B n
  have e (n) : ξ (D n) ≤ Conditional.dyad (k n) := by
    unfold ξ D
    rw [←Measure.map_apply (measurable_shift _) (m n),p.joint_back]
    exact ind n
  have t : Tendsto Conditional.dyad atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))
  have u : Tendsto (ξ ∘ D) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (t.comp go)
      (fun _ => bot_le) e
  have v := tendsto_setLIntegral_zero (Measure.lintegral_rnDeriv_lt_top p.μ ξ).ne u
  have q : Tendsto (fun n => p.μ (B n)) atTop (𝓝 0) := by
    apply v.congr'
    filter_upwards with n
    rw [Measure.setLIntegral_rnDeriv (show p.μ ≪ ξ from p.ac)]
    exact (p.moves_back _).measure_preimage (m n).nullMeasurableSet
  simpa only [Function.comp_def,Measure.real_def,ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp q

end Law

end CutOverlaps.History.Junction
end

/-! Saving a linear number of bits has probability tending to zero
under the true law. This suffices for convergence of the entropy
loss, even with infinite mutual information across the cut. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}

variable [Countable A] [MeasurableSingletonClass A]

namespace WordInfo
open Report Average

variable {X Y : Type*} {U : ℕ → Path A → X} {V : ℕ → Path A → Y}
    (K : ∀ n, Conditional p.μ (U n)) (L : ∀ n, Conditional p.μ (V n))

theorem loss (c : FiniteCost p.μ (letter A)) (b : ℕ → ℕ)
    (ref : ∀ n x y, V n x = V n y → U n x = U n y)
    (ind : ∀ n k, joint p.μ (b n) ((K n).saving (L n) (reading A n) k) ≤
      Conditional.dyad k) :
    Tendsto (fun n => (K n).entropy (reading A n)/n -
      (L n).entropy (reading A n)/n) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    refine Eventually.of_forall fun n => ha.trans_le (sub_nonneg.mpr
      (div_le_div_of_nonneg_right ((L n).refine (K n) (reading A n)
        (finite c n) ?_) (Nat.cast_nonneg _)))
    filter_upwards [(L n).fibre] with x hx
    exact hx.mono fun y hy => ref n y x hy
  intro a ha
  let k := Density.index (a/2)
  have pos := half_pos ha
  have t : Tendsto k atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pos)
  let B n := (K n).saving (L n) (reading A n) (k n)
  have m (n) : MeasurableSet (B n) := (K n).saving_m (L n) (reading A n) (k n)
  have s := p.transfer b k t m (fun n => ind n (k n))
  have q := rare_surprise c m s K
  filter_upwards [q.eventually_lt_const pos,eventually_gt_atTop (0:ℕ)] with n hn pn
  have l := (K n).saving_le (L n) (reading A n) (finite c n) (k n)
  have u := div_le_div_of_nonneg_right l (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  rw [add_div,add_div] at u
  have a1 : (k n:ℝ)/n ≤ a/2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr pn),mul_comm]
    exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) pos.le)
  unfold B at hn
  linarith only [u,a1,hn]

end WordInfo

end CutOverlaps.History.Junction
end

/-! The exact conditional block information with the entire past
given. Revealing one symbol advances the conditional row. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

theorem block_step (n : ℕ) : ∀ᵐ x ∂p.μ,
    (rows p h).probability (reading A (n+1)) x = (rows p h).probability (letter A) x *
    (rows p h).probability (reading A n) (shift 1 x) := by
  have bw : MeasurePreserving (shift (-1)) p.μ p.μ := by simpa using p.moves_back 1
  have fw := p.erg.toMeasurePreserving
  have rt : Function.RightInverse (shift (-1)) (shift 1 : Path A → _) := by
    intro x
    simp [add_at]
  let K := rows p h
  let L := K.advance (signal_m h.measurable) fw bw rt
  let T := (reading A n).pull fw.measurable
  filter_upwards [K.chain_row L T (letter A) h.transition] with x hx
  have e : (reading A (n+1)).fibre (reading A (n+1) x) =
      (T.pair (letter A)).fibre (T.pair (letter A) x) := by
    ext y
    change chunk (n+1) y = chunk (n+1) x ↔
      (chunk n (shift 1 y),y 0) = (chunk n (shift 1 x),x 0)
    simp only [WordInfo.first,List.cons.injEq,Prod.mk.injEq,and_comm]
  change K.probability _ _ = K.probability _ _ * K.probability _ _
  have z : K.probability (reading A (n+1)) x = K.probability (T.pair (letter A)) x :=
    congrArg (fun B : Set (Path A) => K.row x B) e
  rw [z,hx]
  congr 1
  unfold Conditional.probability L Conditional.advance
  rw [ProbabilityTheory.Kernel.comap_apply,ProbabilityTheory.Kernel.map_apply _ bw.measurable,
    Measure.map_apply bw.measurable (T.fibre_m _)]
  congr 1
  ext y
  change chunk n (shift 1 (shift (-1) y)) = _ ↔ _
  rw [rt y]
  rfl

variable {p}
theorem block_entropy (c : Report.FiniteCost p.μ (letter A)) (n : ℕ) :
    (rows p h).entropy (reading A n) = n * uncertainty p h := by
  let K := rows p h
  induction n with
  | zero =>
    have e : K.surprise (reading A 0) = fun _ => 0 := by
      funext x
      exact congrFun (WordInfo.empty_info (K.row x)) x
    change (∫ x, K.surprise (reading A 0) x ∂p.μ) = _
    simp [e]
  | succ n ih =>
    have fw := p.erg.toMeasurePreserving
    have ci := (K.cost (reading A n) (WordInfo.finite c n)).1
    have e : K.surprise (reading A (n+1)) =ᵐ[p.μ]
        fun x => K.surprise (letter A) x + K.surprise (reading A n) (shift 1 x) := by
      filter_upwards [block_step p h n,K.positive (letter A),
        fw.quasiMeasurePreserving.ae (K.positive (reading A n))] with x hx px qx
      unfold Conditional.surprise
      rw [hx,ENNReal.toReal_mul,Report.bits_mul px qx]
    have a := integral_map fw.measurable.aemeasurable (show
      AEStronglyMeasurable (K.surprise (reading A n)) (p.μ.map (shift 1)) from
      (K.surprise_m (reading A n)).aestronglyMeasurable)
    rw [fw.map_eq] at a
    change (∫ x, K.surprise (reading A (n+1)) x ∂p.μ) = _
    have j : Integrable (fun x => K.surprise (reading A n) (shift 1 x)) p.μ :=
      fw.integrable_comp_of_integrable ci
    rw [integral_congr_ae e,integral_add (K.cost _ c).1 j,←a]
    change uncertainty p h + (rows p h).entropy (reading A n) = _
    rw [ih,Nat.cast_succ,add_mul,one_mul,add_comm]

end MetricFactor

end CutOverlaps.History.Junction
end
