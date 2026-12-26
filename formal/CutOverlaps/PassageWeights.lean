import CutOverlaps.JunctionMoments
import CutOverlaps.JunctionRecutting
import CutOverlaps.PassageTargets
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

/-! Shift to the end of the first retained finite block and apply the two-end estimate there. This proves an additive comparison for every finite number of deterministic gaps. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Gaps

variable {j l : ℕ → ℕ} {i : ℕ} {W : ℕ → K → ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable {F : Packet A → ℝ}

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem shift_step (p : Law A) (U : A → K) (d : Admissible W) (j l : ℕ → ℕ) (n i : ℕ)
    (m : Measurable F) :
    (∫ y, value U W j l (n+1) i y * F (collect j l (n+1) i y) ∂p.pair.snd) =
      ∫ x, inspect U W j l n i (F ∘ attachPast (l i)) x ∂p.μ := by
  have u : Measurable (fun y => value U W j l (n+1) i y * F (collect j l (n+1) i y)) :=
    (d.value_m U j l (n+1) i).mul (m.comp (collect_m j l (n+1) i))
  have v := d.inspect_m U j l n i (m.comp (attachPast_m (l i)))
  have mv := p.moves (l i)
  have eq := integral_map (μ := p.μ) mv.measurable.aemeasurable v.aestronglyMeasurable
  rw [mv.map_eq] at eq
  rw [←future_law,integral_map future_m.aemeasurable u.aestronglyMeasurable,eq]
  apply integral_congr_ae
  filter_upwards with x
  simp only [value,collect,later_path,turn_path,inspect,both,Bridge.ends,Function.comp_apply,
    attachPast,recent_path,mul_assoc]

variable [IsProbabilityMeasure ν]

theorem compared (h : TwoEnds p U a ν ρ e) (d : Admissible W)
    (j l : ℕ → ℕ) (n i : ℕ) : Compared p U a ν ρ W j l n i := by
  induction n generalizing i with
  | zero =>
    intro F m _
    simp only [value,collect,product,factor,error,Finset.range_zero,Finset.prod_empty,
      Finset.sum_empty,one_mul,integral_map finish_m.aemeasurable m.aestronglyMeasurable,
      sub_self,abs_zero,le_refl]
  | succ n ih =>
    intro F m b
    rw [shift_step p U d j l n i m,product_step,
      integral_map (attachPast_m _).aemeasurable m.aestronglyMeasurable]
    exact peel h d (ih (i+1)) (m.comp (attachPast_m (l i))) (fun z => b _)

theorem consecutive (h : TwoEnds p U a ν ρ e) (d : Admissible W)
    (j l : ℕ → ℕ) (n : ℕ) {H : Stream A × Packet A → ℝ}
    (m : Measurable H) (b : ∀ z, H z ∈ Icc 0 1) :
    |(∫ x, inspect U W j l n 0 H x ∂p.μ) -
      factor U a ν W j (n+1) 0 * ∫ z, H z ∂p.pair.fst.prod (product p l n 1)| ≤
      error p U a ν ρ W j (n+1) 0 :=
  peel h d (compared h d _ _ n 1) m b

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! The weighted pushforward on all retained coordinates, including both infinite ends. Uniform event estimates are on the actual measures. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Gaps

variable {j l : ℕ → ℕ} {i : ℕ} {W : ℕ → K → ℝ}

def kept (j l : ℕ → ℕ) (n : ℕ) (x : Path A) : Stream A × Packet A :=
  (past x,collect j l n 1 (future (shift (j 0) x)))

def weight (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n : ℕ) (x : Path A) :=
  W 0 (R U (j 0) x) * value U W j l n 1 (future (shift (j 0) x))

def observed (p : Law A) (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n : ℕ) :=
  (p.μ.withDensity (fun x => ENNReal.ofReal (weight U W j l n x))).map (kept j l n)

def marginals (p : Law A) (l : ℕ → ℕ) (n : ℕ) :=
  p.pair.fst.prod (product p l n 1)

variable [Countable A] [MeasurableSingletonClass A]

instance marginals_probability (p : Law A) (l : ℕ → ℕ) (n : ℕ) :
    IsProbabilityMeasure (marginals p l n) := by
  unfold marginals
  infer_instance

theorem kept_m (j l : ℕ → ℕ) (n : ℕ) : Measurable (kept (A := A) j l n) :=
  past_m.prodMk ((collect_m _ _ _ _).comp (future_m.comp (measurable_shift _)))

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem Admissible.weight_m (d : Admissible W) (U : A → K) (j l : ℕ → ℕ) (n : ℕ) :
    Measurable (weight U W j l n) :=
  ((d.measurable _).comp (R_m U _)).mul
    ((d.value_m U j l n 1).comp (future_m.comp (measurable_shift _)))

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem Admissible.weight_unit (d : Admissible W) (U : A → K) (j l : ℕ → ℕ) (n : ℕ)
    (x : Path A) : weight U W j l n x ∈ Icc 0 1 :=
  unit_product (d.unit 0 _) (d.value_unit U j l n 1 _)

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem observed_mass (d : Admissible W) (p : Law A) (U : A → K)
    (j l : ℕ → ℕ) (n : ℕ) {S : Set (Stream A × Packet A)} (m : MeasurableSet S) :
    (observed p U W j l n).real S =
      ∫ x, inspect U W j l n 0 (Bridge.bit S) x ∂p.μ := by
  have ms := kept_m j l n m
  have eq (x : Path A) : inspect U W j l n 0 (Bridge.bit S) x =
      (kept j l n ⁻¹' S).indicator (weight U W j l n) x := by
    change W 0 _ * (value U W j l n 1 _ * Bridge.bit S (kept j l n x)) = _
    rw [←mul_assoc,Bridge.bit_comp]
    by_cases a : x ∈ kept j l n ⁻¹' S
    · rw [Bridge.bit,indicator_of_mem a,indicator_of_mem a,mul_one]
      rfl
    rw [Bridge.bit,indicator_of_notMem a,indicator_of_notMem a,mul_zero]
  simp_rw [eq]
  rw [measureReal_def,observed,Measure.map_apply (kept_m _ _ _) m,withDensity_apply _ ms,
    integral_indicator ms,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun x => (d.weight_unit U j l n x).1)) (d.weight_m _ _ _ _).aestronglyMeasurable]

theorem events [IsProbabilityMeasure ν] (h : TwoEnds p U a ν ρ e)
    (d : Admissible W) (j l : ℕ → ℕ) (n : ℕ) {S : Set (Stream A × Packet A)}
    (m : MeasurableSet S) :
    |(observed p U W j l n).real S -
        factor U a ν W j (n+1) 0 * (marginals p l n).real S| ≤
      error p U a ν ρ W j (n+1) 0 := by
  have z := consecutive h d j l n (Bridge.bit_m m) (Bridge.bit_range S)
  rw [show (∫ z, Bridge.bit S z ∂p.pair.fst.prod (product p l n 1)) =
      (marginals p l n).real S by
    rw [Bridge.bit,integral_indicator_const _ m,smul_eq_mul,mul_one]
    rfl] at z
  rw [observed_mass d p U j l n m]
  exact z

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! The recursive retained data and weight in ordinary path coordinates. Bridge zero starts at zero. For i ≥ 1 the i-th retained block of length l i precedes bridge i. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Gaps

variable {j l : ℕ → ℕ} {i : ℕ} {W : ℕ → K → ℝ}

def stopAt (j l : ℕ → ℕ) : ℕ → ℕ
  | 0 => j 0
  | i+1 => stopAt j l i + l (i+1) + j (i+1)

def startAt (j l : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => stopAt j l i + l (i+1)

theorem timings (j l : ℕ → ℕ) (i : ℕ) :
    stopAt j l i = startAt j l i + j i := by
  cases i <;> simp [stopAt,startAt]

omit [MeasurableSpace A]

theorem later_at (n m : ℕ) (x : Path A) :
    later m (future (shift n x)) = future (shift ((n+m:ℕ):ℤ) x) := by
  funext i
  simp only [later,future_at,shift,Nat.cast_add]
  congr 1
  omega

theorem collect_path (j l : ℕ → ℕ) (n i : ℕ) (x : Path A) :
    collect j l n i.succ (future (shift (stopAt j l i) x)) =
      (⟨(List.range' i n).map (fun k =>
        chunk (l (k+1)) (shift (stopAt j l k) x))⟩,
        future (shift (stopAt j l (i+n)) x)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq (y : Path A) (m : ℕ) : List.ofFn (first m (future y)) = chunk m y := by
      unfold chunk
      exact congrArg List.ofFn (funext (fun i => future_at y i.val))
    have stop : stopAt j l i + l (i+1) + j (i+1) = stopAt j l (i+1) := rfl
    rw [collect,later_at,later_at,stop,ih]
    simp only [attach,eq,List.range'_succ,List.map_cons,show i+(n+1) = i+1+n by omega]

theorem kept_path (j l : ℕ → ℕ) (n : ℕ) (x : Path A) :
    kept j l n x = (past x,
      ⟨(List.range' 0 n).map (fun i => chunk (l (i+1)) (shift (stopAt j l i) x))⟩,
      future (shift (stopAt j l n) x)) := by
  have h := collect_path j l n 0 x
  rw [zero_add] at h
  exact congrArg (Prod.mk (past x)) h

omit [MetricSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
theorem value_path (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n i : ℕ) (x : Path A) :
    value U W j l n i.succ (future (shift (stopAt j l i) x)) =
      ∏ k ∈ Finset.range n, W (i+1+k)
        (R U (j (i+1+k)) (shift (startAt j l (i+1+k)) x)) := by
  induction n generalizing i with
  | zero => simp [value]
  | succ n ih =>
    have stop : stopAt j l i + l (i+1) + j (i+1) = stopAt j l (i+1) := rfl
    rw [value,later_at,later_at,stop,turn_path,ih,Finset.prod_range_succ',Nat.add_zero,mul_comm]
    apply congrArg (· * _)
    refine Finset.prod_congr rfl ?_
    intro k _
    rw [show i+1+1+k = i+1+(k+1) by omega]

omit [MetricSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
theorem weight_path (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n : ℕ) (x : Path A) :
    weight U W j l n x =
      ∏ i ∈ Finset.range (n+1), W i (R U (j i) (shift (startAt j l i) x)) := by
  have eq : shift ((startAt j l 0):ℤ) x = x := by
    funext i
    simp [shift,startAt]
  rw [weight,Finset.prod_range_succ',eq,mul_comm]
  apply congrArg (· * _)
  have h := value_path U W j l n 0 x
  simpa only [stopAt,Nat.zero_add,Nat.add_comm 1] using h

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! The actual variation of the signed difference. We use half the Jordan variation as in the unweighted formula. The event estimate is retained separately because weighted measures can have different masses. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Gaps

variable {j l : ℕ → ℕ} {i : ℕ} {W : ℕ → K → ℝ}

theorem variation_le {X : Type*} [MeasurableSpace X] (μ η : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure η] {b : ℝ}
    (events : ∀ S, MeasurableSet S → |μ.real S - η.real S| ≤ b) :
    (μ.toSignedMeasure - η.toSignedMeasure).totalVariation.real univ / 2 ≤ b := by
  let s := μ.toSignedMeasure - η.toSignedMeasure
  obtain ⟨S,m,h₁,h₂,e₁,e₂⟩ := s.toJordanDecomposition_spec
  change s.totalVariation.real univ / 2 ≤ b
  rw [SignedMeasure.totalVariation,measureReal_add_apply,e₁,e₂,
    measureReal_def,measureReal_def,SignedMeasure.toMeasureOfZeroLE_apply s h₁ m .univ,
    SignedMeasure.toMeasureOfLEZero_apply s h₂ m.compl .univ,
    ENNReal.coe_toReal,ENNReal.coe_toReal]
  change (s (S ∩ univ) + -s (Sᶜ ∩ univ)) / 2 ≤ b
  rw [inter_univ,inter_univ,show s S = _ from Measure.toSignedMeasure_sub_apply m,
    show s Sᶜ = _ from Measure.toSignedMeasure_sub_apply m.compl]
  linarith only [(abs_le.mp (events S m)).2,(abs_le.mp (events Sᶜ m.compl)).1]

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem Admissible.observed_finite (d : Admissible W) (p : Law A) (U : A → K)
    (j l : ℕ → ℕ) (n : ℕ) : IsFiniteMeasure (observed p U W j l n) := by
  let f := fun x => ENNReal.ofReal (weight U W j l n x)
  have b : p.μ.withDensity f ≤ p.μ := by
    refine (withDensity_mono (g := 1) ?_).trans_eq withDensity_one
    exact ae_of_all _ (fun x => (ENNReal.ofReal_le_ofReal
      (d.weight_unit U j l n x).2).trans_eq ENNReal.ofReal_one)
  letI := isFiniteMeasure_of_le p.μ b
  exact Measure.isFiniteMeasure_map _ _

def scaled (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n : ℕ) :=
  (factor U a ν W j (n+1) 0).toNNReal • marginals p l n

variable [Countable A] [MeasurableSingletonClass A]

instance scaled_finite (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n : ℕ) : IsFiniteMeasure (scaled p U a ν W j l n) := by
  unfold scaled
  infer_instance

def tv (p : Law A) (U : A → K) (a : A) (ν : Measure (N U)) (d : Admissible W)
    (j l : ℕ → ℕ) (n : ℕ) : ℝ :=
  letI := d.observed_finite p U j l n
  ((observed p U W j l n).toSignedMeasure -
    (scaled p U a ν W j l n).toSignedMeasure).totalVariation.real univ / 2

theorem tv_le [IsProbabilityMeasure ν] (h : TwoEnds p U a ν ρ e)
    (d : Admissible W) (j l : ℕ → ℕ) (n : ℕ) :
    tv p U a ν d j l n ≤ error p U a ν ρ W j (n+1) 0 := by
  letI := d.observed_finite p U j l n
  have pos : 0 ≤ factor U a ν W j (n+1) 0 :=
    Finset.prod_nonneg fun _ _ => integral_nonneg (fun r => (d.unit _ r).1)
  refine variation_le (observed p U W j l n) (scaled p U a ν W j l n) ?_
  intro S m
  rw [scaled,measureReal_nnreal_smul_apply,Real.toNNReal_of_nonneg pos]
  exact events h d j l n m

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! The number of gaps and the weights stay fixed. The threshold is independent of every retained length and of every measurable event, including those which see either or both infinite ends. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Gaps

variable {j l : ℕ → ℕ} {i : ℕ} {W : ℕ → K → ℝ}

variable [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure ν]
variable {δ : ℝ}

theorem from_individual (h : TwoEnds p U a ν ρ e) (d : Admissible W)
    (n : ℕ) (j : ℕ → ℕ)
    (small : ∀ i ≤ n, discrepancy p U a ν ρ (W i) (j i) < δ / (n+1:ℕ)) :
    ∀ l : ℕ → ℕ, tv p U a ν d j l n < δ ∧
      ∀ S, MeasurableSet S →
        |(observed p U W j l n).real S -
          factor U a ν W j (n+1) 0 * (marginals p l n).real S| < δ := by
  have close : error p U a ν ρ W j (n+1) 0 < δ := by
    unfold error
    calc
      _ < ∑ _i ∈ Finset.range (n+1), δ / (n+1:ℕ) := by
        refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) ?_
        intro i hi
        rw [Nat.zero_add]
        exact small i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = δ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
  exact fun l => ⟨(tv_le h d j l n).trans_lt close,fun _ m => (events h d j l n m).trans_lt close⟩

theorem schedules (h : TwoEnds p U a ν ρ e) (d : Admissible W) (n : ℕ)
    (J : ℕ → ℕ → ℕ)
    (small : ∀ i ≤ n, Tendsto (fun k => discrepancy p U a ν ρ (W i) (J k i))
      atTop (𝓝 0)) (pos : 0 < δ) :
    ∀ᶠ k in atTop, ∀ l : ℕ → ℕ, tv p U a ν d (J k) l n < δ ∧
      ∀ S, MeasurableSet S →
        |(observed p U W (J k) l n).real S -
          factor U a ν W (J k) (n+1) 0 * (marginals p l n).real S| < δ := by
  have b : 0 < δ / (n+1:ℕ) := by positivity
  have u : ∀ᶠ k in atTop, ∀ i ∈ Iic n,
      discrepancy p U a ν ρ (W i) (J k i) < δ / (n+1:ℕ) :=
    (eventually_all_finite (finite_Iic n)).mpr fun i hi =>
      (small i hi).eventually (gt_mem_nhds b)
  exact u.mono (fun k hk => from_individual h d n (J k) hk)

theorem uniform [CompactSpace K] (h : TwoEnds p U a ν ρ e) (d : Admissible W)
    (n : ℕ) (c : ∀ i ≤ n, Continuous (W i)) (pos : 0 < δ) :
    ∃ J : ℕ, ∀ j : ℕ → ℕ, (∀ i ≤ n, J ≤ j i) →
      ∀ l : ℕ → ℕ, tv p U a ν d j l n < δ ∧
        ∀ S, MeasurableSet S →
          |(observed p U W j l n).real S -
            factor U a ν W j (n+1) 0 * (marginals p l n).real S| < δ := by
  have b : 0 < δ / (n+1:ℕ) := by positivity
  have u : ∀ᶠ m in atTop, ∀ i ∈ Iic n,
      discrepancy p U a ν ρ (W i) m < δ / (n+1:ℕ) :=
    (eventually_all_finite (finite_Iic n)).mpr fun i hi =>
      (h.small (c i hi)).eventually (gt_mem_nhds b)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp u
  exact ⟨J,fun j hj => from_individual h d n j (fun i hi => hJ _ (hj i hi) i hi)⟩

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! Weighted multigap convergence with continuous and boundary-null indicator tests in any mixture. Only the limiting coset at a tested gap matters for the boundary condition. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem TwoEnds.indicator (h : TwoEnds p U a ν ρ e) {D : Set K} (m : MeasurableSet D)
    {j : ℕ → ℕ} (grow : Tendsto j atTop atTop) {v : K ⧸ N U}
    (phase : Tendsto (fun k => angle U a ^ (j k)) atTop (𝓝 v))
    (null : cosetLaw U ν v (frontier D) = 0) :
    Tendsto (fun k => discrepancy p U a ν ρ (Bridge.bit D) (j k)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun y hy => Eventually.of_forall (fun _ => hy.trans_le (discrepancy_nn ..)),?_⟩
  intro y hy
  obtain ⟨f,g,cf,cg,bf,bg,l,r,small⟩ := continuous_bracket _ null hy
  have lim := (((h.small cf).comp grow).add ((h.small cg).comp grow)).add
    ((phase_weak ν phase cg).sub (phase_weak ν phase cf))
  rw [zero_add,zero_add] at lim
  filter_upwards [lim.eventually (gt_mem_nhds small)] with k hk
  exact (h.sandwich _ cf cg (Bridge.bit_m m) bf bg (Bridge.bit_range D) l r).trans_lt hk

namespace Gaps

variable [Countable A] [MeasurableSingletonClass A] {W : ℕ → K → ℝ}

theorem mixed (h : TwoEnds p U a ν ρ e) (d : Admissible W) (n : ℕ)
    (J : ℕ → ℕ → ℕ) (grow : ∀ i ≤ n, Tendsto (fun k => J k i) atTop atTop)
    (tests : ∀ i ≤ n, Continuous (W i) ∨
      ∃ (D : Set K) (v : K ⧸ N U), W i = Bridge.bit D ∧ MeasurableSet D ∧
        Tendsto (fun k => angle U a ^ J k i) atTop (𝓝 v) ∧
        cosetLaw U ν v (frontier D) = 0)
    {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ k in atTop, ∀ l : ℕ → ℕ, tv p U a ν d (J k) l n < δ ∧
      ∀ S, MeasurableSet S →
        |(observed p U W (J k) l n).real S -
          factor U a ν W (J k) (n+1) 0 * (marginals p l n).real S| < δ := by
  refine schedules h d n J ?_ pos
  intro i hi
  rcases tests i hi with c | ⟨D,v,q,m,phase,null⟩
  · exact (h.small c).comp (grow i hi)
  rw [q]
  exact h.indicator m (grow i hi) phase null

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! The common input to the two counterexamples is a two-sided tape of independent fair bits. Its past and future generate a trivial common field. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Coin

open Tail

abbrev Bit := Fin 2

def coin : Measure Bit := Digit.flat 2

instance coin_probability : IsProbabilityMeasure coin := Digit.flat_prob

theorem mass (x : Bit) : coin.real {x} = 1/2 := by
  rw [coin,Sharp.Weight.rate]
  norm_num

def tape : Law Bit where
  μ := Line.independent coin
  prob := inferInstance
  erg := (Line.bernoulli coin).ergodic one_ne_zero
  ac := by rw [Line.independent_splice]

theorem site (i : ℤ) : MeasurePreserving (fun x : Path Bit => x i) tape.μ coin :=
  ⟨measurable_pi_apply i,Measure.infinitePi_map_eval (fun _ : ℤ => coin) i⟩

theorem sites {n : ℕ} (pos : 0 < n) :
    MeasurePreserving (fun x : Path Bit => (x 0,x n)) tape.μ (coin.prod coin) := by
  let s := fun x : Path Bit => (x 0,x n)
  have m : Measurable s := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have cut : MeasurePreserving (splice n) (tape.μ.prod tape.μ) tape.μ :=
    ⟨measurable_splice _,Line.independent_splice coin _⟩
  have eq : s ∘ splice n = Prod.map (fun x : Path Bit => x 0) (fun x : Path Bit => x n) := by
    funext z
    simp [s,splice,pos]
    rfl
  exact ⟨m,by
    rw [←cut.map_eq,Measure.map_map m cut.measurable,eq]
    exact ((site 0).prod (site n)).map_eq⟩

theorem full : Bridge.AllLetters tape := by
  intro x
  have h : 0 < coin.real {x} := by rw [mass]; norm_num
  rw [measureReal_def,←(site 0).map_eq,
    Measure.map_apply (site 0).measurable (measurableSet_singleton _)] at h
  exact (ENNReal.toReal_pos_iff.mp h).1.ne'

theorem split : tape.pair = independent tape := by
  rw [independent,←Touch.split]
  change _ = (joint (Line.independent coin) 0).map _
  rw [Line.independent_splice]
  rfl

theorem trivial : CommonStates.Readout.Trivial tape.pair := by
  intro U hu
  refine CommonStates.Readout.trivial_below_fifth tape.domination (C := 0) (by norm_num) ?_ hu
  intro t ht
  have zero : (tape.pair.fst.prod tape.pair.snd)
      {z | t < |(tape.pair.rnDeriv (tape.pair.fst.prod tape.pair.snd) z).toReal - 1|} = 0 := by
    have eq : tape.pair.fst.prod tape.pair.snd = tape.pair := split.symm
    rw [eq]
    have b : ∀ᵐ z ∂tape.pair,
        ¬t < |(tape.pair.rnDeriv tape.pair z).toReal - 1| := by
      filter_upwards [Measure.rnDeriv_self tape.pair] with z hz
      simp [hz,ht.le]
    simpa only [not_not] using ae_iff.mp b
  rw [measureReal_def,zero,ENNReal.toReal_zero,mul_zero]

end Coin

end CutOverlaps.History.Junction.Rotor
end

/-! A fixed normalization of Haar probability for the examples, by taking the whole compact group as the normalizing compact. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Examples

variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def allGroup : TopologicalSpace.PositiveCompacts G :=
  ⟨⟨univ,isCompact_univ⟩,by simp⟩

def haarP : Measure G := Measure.haarMeasure (allGroup G)

instance haarP_haar : (haarP G).IsHaarMeasure := by unfold haarP; infer_instance

instance haarP_prob : IsProbabilityMeasure (haarP G) :=
  ⟨Measure.haarMeasure_self (K₀ := allGroup G)⟩

omit [CompactSpace G] in
theorem no_atoms [T1Space G] [Infinite G] (μ : Measure G)
    [μ.IsHaarMeasure] [IsProbabilityMeasure μ] : NoAtoms μ := by
  constructor
  intro g
  rw [μ.haar_singleton]
  by_contra ne
  exact measure_ne_top μ univ
    (infinite_univ.meas_eq_top ⟨_,ne,fun x _ => (μ.haar_singleton x).ge⟩)

end Examples

end CutOverlaps.History.Junction.Rotor
end

/-! The adjacent-sign process. The joint cut density is bounded by two. Every positive gap gives independence of the complete, reindexed ends. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Signs

open Coin Sharp

abbrev Letter := Bit × Bit

abbrev display : Path Bit → Path Letter := Window.showTape id Prod.mk

theorem lower (i : Bit) : 1 ≤ 2 * coin.real {i} := by rw [mass]; norm_num

def source : Law Letter :=
  Window.law id Prod.mk coin (MeasurePreserving.id coin) (by norm_num : (0:ℝ) ≤ 2) lower

theorem read : MeasurePreserving display tape.μ source.μ := Window.read_mp id Prod.mk coin

theorem domination : source.μ ≤ (2:ℝ≥0∞) • joint source.μ 0 := by
  have b := Window.domination id Prod.mk coin (MeasurePreserving.id coin)
    (by norm_num : (0:ℝ) ≤ 2) lower
  norm_num only [ENNReal.ofReal_ofNat] at b
  exact b

theorem cut_domination : source.pair ≤ (2:ℝ≥0∞) • independent source := by
  have u := Measure.map_mono domination (CommonStates.Process.m_cut 0)
  rw [Measure.map_smul,Touch.split] at u
  exact u

theorem origin : MeasurePreserving (fun x : Path Letter => x 0) source.μ (coin.prod coin) := by
  refine ⟨measurable_pi_apply _,?_⟩
  rw [←read.map_eq,Measure.map_map (measurable_pi_apply _) read.measurable]
  simpa only [Nat.cast_one] using (sites (Nat.succ_pos 0)).map_eq

theorem full : Bridge.AllLetters source := by
  rintro ⟨i,j⟩
  have pos : 0 < (coin.prod coin).real {(i,j)} := by
    rw [←singleton_prod_singleton,measureReal_prod_prod,mass,mass]
    norm_num
  rw [measureReal_def,←origin.map_eq,
    Measure.map_apply origin.measurable (measurableSet_singleton _)] at pos
  exact (ENNReal.toReal_pos_iff.mp pos).1.ne'

theorem apart (hn : 0 < n) :
    IndepFun past (future ∘ shift n) source.μ := by
  let I := Iio (0:ℤ)
  let J := Ici (n:ℤ)
  have sep : ∀ i ∈ I, ∀ j ∈ J, i+1 < j ∨ j+1 < i := by
    intro i hi j hj
    change i < 0 at hi
    change n ≤ j at hj
    omega
  let L := fun x : I → Letter => fun i : ℕ => x ⟨-(i:ℤ)-1,by show _ < (0:ℤ); omega⟩
  let R := fun x : J → Letter => fun i : ℕ => x ⟨(i:ℤ)+n,by show (n:ℤ) ≤ _; omega⟩
  have ml : Measurable L := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have mr : Measurable R := measurable_pi_lambda _ (fun _ => measurable_pi_apply _)
  have h : IndepFun I.restrict J.restrict source.μ := Window.one id Prod.mk coin I J sep
  have right : R ∘ J.restrict = future ∘ shift (A := Letter) n := by
    funext x i
    rw [Function.comp_apply,Function.comp_apply,future_at]
    rfl
  rw [←right]
  exact h.comp ml mr

theorem beta_zero (hn : 0 < n) : source.μ.map (Bridge.ends n) = independent source := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map past_m.aemeasurable
    (future_m.comp (measurable_shift _)).aemeasurable).mp (apart hn)
  rw [Gaps.past_law,←Measure.map_map future_m (measurable_shift _),
    (source.moves n).map_eq,Gaps.future_law] at h
  exact h

end Signs

end CutOverlaps.History.Junction.Rotor
end
