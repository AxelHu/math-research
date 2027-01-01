import Heights.Laws

/-! # A height-independent bound on Lipschitz tests -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Integrals

open scoped BoundedContinuousFunction
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable {μ : S → Measure X} {ν : Measure X} (Z : Images P H μ ν)
variable {f : X →ᵇ ℝ} {k : ℝ}

def child (s : S) (i : I) : C(X,X) := ⟨Z.act s i,Z.cont s i⟩

def read (B : S → Measure X) (s : S) (f : X →ᵇ ℝ) := ∫ x, f x ∂B s

def branch (F : S → (X →ᵇ ℝ) → ℝ) (s : S) (f : X →ᵇ ℝ) :=
  ∑ i, P.p s i * F (P.move s i) (f.compContinuous (child Z s i))

lemma transfer_read [∀ s, IsFiniteMeasure (B s)] (s : S)
    (hb : ∀ E, MeasurableSet E →
      (B s).real E = ∑ i, P.p s i * (B (P.move s i)).real (Z.act s i ⁻¹' E))
    (f : X →ᵇ ℝ) : read B s f = branch Z (read B) s f := by
  let m (i : I) := (B (P.move s i)).map (Z.act s i)
  let q (i : I) := ENNReal.ofReal (P.p s i)
  have hn (i : I) : q i ≠ ∞ := ENNReal.ofReal_ne_top
  have he : B s = ∑ i, q i • m i := by
    apply Measure.ext
    intro F hf
    rw [Measure.finset_sum_apply]
    have ht (i : I) (_ : i ∈ Finset.univ) : (q i • m i) F ≠ ∞ := by
      rw [Measure.smul_apply,smul_eq_mul]
      exact ENNReal.mul_ne_top (hn i) (measure_ne_top _ _)
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
      (ENNReal.sum_ne_top.mpr ht)).mp
    rw [ENNReal.toReal_sum ht]
    refine (hb F hf).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul]
    unfold m q
    rw [ENNReal.toReal_ofReal (P.nonneg s i),Measure.map_apply (Z.cont s i).measurable hf]
    rfl
  unfold read branch
  rw [he,integral_finset_sum_measure (fun i _ ↦ (f.integrable (m i)).smul_measure (hn i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_smul_measure,smul_eq_mul]
  unfold q m
  rw [ENNReal.toReal_ofReal (P.nonneg s i),
    integral_map (Z.cont s i).measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  rfl

lemma read_offset [IsFiniteMeasure (B s)] (f : X →ᵇ ℝ) (c : ℝ) :
    read B s (f - BoundedContinuousFunction.const X c) = read B s f - (B s).real univ * c := by
  change (∫ z, f z - c ∂B s) = _
  rw [integral_sub (f.integrable _) (integrable_const _),integral_const,smul_eq_mul]
  rfl

end Integrals

section Cancel

open scoped BoundedContinuousFunction
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable {μ : S → Measure X} {ν : Measure X} (Z : Images P H μ ν)
variable {f : X →ᵇ ℝ} {k : ℝ}
variable (T : Trap Z.act K ρ) (w : Walk P H M D J)
    (R : Family P H M D L Z.act K B)
    [∀ s, IsProbabilityMeasure (μ s)] (hm : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)

def Osc (K : Set X) (k : ℝ) (f : X →ᵇ ℝ) :=
  0 ≤ k ∧ ∀ x ∈ K, ∀ y ∈ K, |f x - f y| ≤ k * dist x y

def center (f : X →ᵇ ℝ) (x : X) := f - BoundedContinuousFunction.const X (f x)

def gap (B μ : S → Measure X) (s : S) (f : X →ᵇ ℝ) :=
  read B s f - (B s).real univ * read μ s f

omit [BorelSpace X] [MeasurableSpace X] in
lemma centered (hf : Osc K k f) (x : X) : Osc K k (center f x) := by
  refine ⟨hf.1,fun u hu v hv ↦ ?_⟩
  change |f u - f x - (f v - f x)| ≤ _
  rw [show f u - f x - (f v - f x) = f u - f v by ring]
  exact hf.2 u hu v hv

omit [BorelSpace X] [MeasurableSpace X] in
lemma center_bound (hk : IsCompact K) (hf : Osc K k f) {x y : X} (hx : x ∈ K) (hy : y ∈ K) :
    |center f x y| ≤ k * Metric.diam K :=
  (hf.2 y hy x hx).trans (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem hk.isBounded hy hx) hf.1)

lemma offset [IsFiniteMeasure (B s)] (f : X →ᵇ ℝ) (c : ℝ) :
    gap B μ s (f - BoundedContinuousFunction.const X c) = gap B μ s f := by
  unfold gap
  rw [read_offset,read_offset,show (μ s).real univ = 1 from probReal_univ]
  ring

lemma gap_center [IsFiniteMeasure (B s)] (f : X →ᵇ ℝ) (x : X) :
    gap B μ s (center f x) = gap B μ s f := offset f (f x)

omit [BorelSpace X] in
lemma read_small [IsFiniteMeasure (B s)] (bound : ∀ᵐ x ∂B s, |f x| ≤ k) :
    |read B s f| ≤ k * (B s).real univ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (bound.mono fun _ hx ↦
    (Real.norm_eq_abs _).trans_le hx)

include T in
omit [BorelSpace X] [∀ s, IsProbabilityMeasure (μ s)] in
lemma shrink (hf : Osc K k f) (s : S) (i : I) :
    Osc K (k*ρ) (f.compContinuous (child Z s i)) := by
  refine ⟨mul_nonneg hf.1 T.rate,fun x hx y hy ↦ ?_⟩
  rw [mul_assoc]
  exact (hf.2 _ (T.maps s i hx) _ (T.maps s i hy)).trans
    (mul_le_mul_of_nonneg_left (T.short s i x hx y hy) hf.1)

include T R hm in
lemma crude (hf : Osc K k f) (s : S) :
    |gap B μ s f| ≤ 2 * (k * Metric.diam K) * V P H M D L s := by
  haveI := R.finite s
  obtain ⟨x,hx⟩ := T.inhabited
  have hh {y : X} := center_bound T.compact hf hx (y := y)
  have h₁ := read_small (B := B) ((R.stays s).mono fun _ hy ↦ hh hy)
  have h₂ := read_small (B := μ) ((hm s).mono fun _ hy ↦ hh hy)
  rw [← gap_center f x,gap]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg measureReal_nonneg]
  refine (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ measureReal_nonneg)).trans_eq ?_
  rw [R.mass s,probReal_univ]
  ring

end Cancel

section Gap

open scoped BoundedContinuousFunction
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable {μ : S → Measure X} {ν : Measure X} (Z : Images P H μ ν)
variable {f : X →ᵇ ℝ} {k : ℝ}
variable (T : Trap Z.act K ρ) (w : Walk P H M D J)
    (R : Family P H M D L Z.act K B)
    [∀ s, IsProbabilityMeasure (μ s)] (hm : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)

include R in
lemma gap_step (hs : 0 < lift H L s) (f : X →ᵇ ℝ) :
    gap B μ s f =
      ∑ i, P.p s i * (gap B μ (P.move s i) (f.compContinuous (child Z s i)) +
        (V P H M D L (P.move s i) - V P H M D L s) *
          read μ (P.move s i) (f.compContinuous (child Z s i))) := by
  haveI := R.finite
  rw [gap,transfer_read Z s (R.push s hs),transfer_read Z s (Z.push s)]
  unfold branch
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gap,R.mass s,R.mass (P.move s i)]
  ring

include T R w hm in
lemma gap_transfer (hs : 0 < lift H L s) (hf : Osc K k f) :
    |gap B μ s f| ≤
      (∑ i, P.p s i * |gap B μ (P.move s i) (f.compContinuous (child Z s i))|) +
        2*(D+J)*(k*Metric.diam K) := by
  haveI := R.finite
  obtain ⟨x,hx⟩ := T.inhabited
  rw [← gap_center f x,gap_step Z R hs]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  let a := 2*(D+J)*(k*Metric.diam K)
  have ha : ∑ i, P.p s i * a = a := P.step_const a s
  unfold a at ha
  rw [← ha,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_nonneg (P.nonneg s i),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (P.nonneg _ _)
  apply (abs_add_le _ _).trans
  apply add_le_add
  · have he : (center f x).compContinuous (child Z s i) =
        f.compContinuous (child Z s i) - BoundedContinuousFunction.const X (f x) := by
      ext y
      rfl
    rw [he,offset]
  · rw [abs_mul]
    have hu : |read μ (P.move s i) ((center f x).compContinuous (child Z s i))| ≤
        k * Metric.diam K := by
      apply le_trans (read_small (f := (center f x).compContinuous (child Z s i)) (k := k*Metric.diam K)
        ((hm (P.move s i)).mono (fun y hy ↦ center_bound (y := Z.act s i y) T.compact hf hx (T.maps s i hy))))
      rw [probReal_univ,mul_one]
    exact mul_le_mul (increment w hs i) hu (abs_nonneg _)
      (mul_nonneg (by norm_num) (add_nonneg w.D0 w.J0))

end Gap

section Relax

open scoped BoundedContinuousFunction
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : S → I → X → X} {K : Set X} {B : S → Measure X}
variable {ρ : ℝ} {W : S → Measure X} {E F : Set X}
variable {μ : S → Measure X} {ν : Measure X} (Z : Images P H μ ν)
variable {f : X →ᵇ ℝ} {k : ℝ}
variable (T : Trap Z.act K ρ) (w : Walk P H M D J)
    (R : Family P H M D L Z.act K B)
    [∀ s, IsProbabilityMeasure (μ s)] (hm : ∀ s, ∀ᵐ x ∂μ s, x ∈ K)

def charge (D J ρ : ℝ) := 2*(D+J)/(1-ρ)

lemma charge_eq (D J : ℝ) (h : ρ < 1) :
    ρ * charge D J ρ + 2*(D+J) = charge D J ρ := by
  have hh : charge D J ρ * (1-ρ) = 2*(D+J) :=
    div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  linarith only [hh]

include T w R hm

lemma relax (s : S) (hf : Osc K k f) (n : ℕ) :
    |gap B μ s f| ≤ k * Metric.diam K *
      (charge D J ρ + 2*ρ^n * V P H M D L s) := by
  have hd := Metric.diam_nonneg (s := K)
  have ha : 0 ≤ charge D J ρ :=
    div_nonneg (mul_nonneg (by norm_num) (add_nonneg w.D0 w.J0)) (sub_nonneg.mpr T.decay.le)
  induction n generalizing s k f with
  | zero =>
    rw [pow_zero,mul_one,mul_add]
    apply (crude Z T R hm hf s).trans
    apply le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg hf.1 hd) ha)
    exact le_of_eq (by ring)
  | succ n ih =>
    by_cases hs : 0 < lift H L s
    · apply (gap_transfer Z T w R hm hs hf).trans
      let a := k*ρ*Metric.diam K
      calc
        _ ≤ P.step (fun t ↦ a * (charge D J ρ + 2*ρ^n * V P H M D L t)) s +
            2*(D+J)*(k*Metric.diam K) := by
          refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
          exact mul_le_mul_of_nonneg_left (ih _ (shrink Z T hf s i)) (P.nonneg s i)
        _ = _ := by
          rw [P.step_smul,P.step_add (fun _ ↦ charge D J ρ) (fun t ↦ 2*ρ^n * V P H M D L t),
            P.step_const,P.step_smul,← harmonic w hs,pow_succ]
          unfold a
          linear_combination k * Metric.diam K * charge_eq D J T.decay
    have hh := le_of_not_gt hs
    rw [dead w hh,gap,read,null R w hh]
    simp only [integral_zero_measure,measureReal_def,Measure.coe_zero,Pi.zero_apply,
      ENNReal.toReal_zero,zero_mul,sub_zero,abs_zero,mul_zero,add_zero]
    exact mul_nonneg (mul_nonneg hf.1 hd) ha

theorem comparison (s : S) (hf : Osc K k f) :
    |read B s f - V P H M D L s * read μ s f| ≤
      k * Metric.diam K * charge D J ρ := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one T.rate T.decay
  have hu := ((tendsto_const_nhds (x := charge D J ρ)).add
    ((ht.const_mul 2).mul_const (V P H M D L s))).const_mul (k*Metric.diam K)
  rw [mul_zero,zero_mul,add_zero] at hu
  rw [← R.mass s]
  exact ge_of_tendsto hu (Eventually.of_forall (fun n ↦ relax Z T w R hm s hf n))

end Relax

end Heights
end
