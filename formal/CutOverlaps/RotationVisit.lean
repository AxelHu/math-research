import CutOverlaps.RotationExcision
import CutOverlaps.RotationIndependent

/-! Select a single adverse event simultaneously on all bad rows
of a partition. No control of the number of possible tests is
needed. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : ℕ → Cells Ω} {E S B : Set Ω} {C : Cells Ω} {a b τ D η : ℝ} {N : ℕ}
    {f : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
variable (ν : Measure Ω) [IsProbabilityMeasure ν]

def adverse (a τ : ℝ) (B E : Set Ω) :=
  MeasurableSet E ∧ a*μ.real B ≤ ν.real (E ∩ B) ∧ μ.real (E ∩ B) ≤ τ*μ.real B

def bad (C : Cells Ω) (a τ : ℝ) :=
  {x | ∃ E, adverse μ ν a τ (C.atPoint x) E}

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem decided (C : Cells Ω) (a τ : ℝ) : fixed C (bad μ ν C a τ) := by
  intro x hx y hy
  unfold bad
  rw [mem_setOf_eq,C.stable hy]
  exact hx

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem elect (C : Cells Ω) (a τ : ℝ) :
    ∃ A, MeasurableSet A ∧ ∀ B ∈ C.parts,
      a*μ.real (bad μ ν C a τ ∩ B) ≤ ν.real (A ∩ B) ∧
      μ.real (A ∩ B) ≤ τ*μ.real (bad μ ν C a τ ∩ B) := by
  let condition B E := adverse μ ν a τ B E
  have sel (B : Set Ω) : ∃ E, MeasurableSet E ∧
      ((∃ T, condition B T) → condition B E) ∧ (¬(∃ T, condition B T) → E = ∅) := by
    by_cases yes : ∃ T, condition B T
    · obtain ⟨T,ht⟩ := yes
      exact ⟨T,ht.1,fun _ => ht,fun no => (no ⟨T,ht⟩).elim⟩
    exact ⟨∅,MeasurableSet.empty,fun h => (yes h).elim,fun _ => rfl⟩
  choose S ms win empty using sel
  let A := ⋃ B ∈ C.parts, S B ∩ B
  refine ⟨A,C.parts.measurableSet_biUnion (fun B hb => (ms B).inter (C.part_meas hb)),?_⟩
  intro B hb
  have same : A ∩ B = S B ∩ B := by
    ext x
    constructor
    · rintro ⟨hx,hb'⟩
      obtain ⟨U,hu,hx',hi⟩ := mem_iUnion₂.mp hx
      rw [←C.eq_of_mem hb hb',C.eq_of_mem hu hi]
      exact ⟨hx',hi⟩
    exact fun h => ⟨mem_iUnion₂.mpr ⟨B,hb,h⟩,h.2⟩
  rw [same]
  have mem (x) (hx : x ∈ B) : x ∈ bad μ ν C a τ ↔ ∃ T, condition B T := by
    rw [bad,mem_setOf_eq,C.eq_of_mem hb hx]
  by_cases yes : ∃ T, condition B T
  · have sub : B ⊆ bad μ ν C a τ := fun x hx => (mem x hx).mpr yes
    rw [inter_eq_self_of_subset_right sub]
    exact (win B yes).2
  have zero : bad μ ν C a τ ∩ B = ∅ :=
    eq_empty_of_forall_notMem (fun x hx => yes ((mem x hx.2).mp hx.1))
  simp only [zero,empty B yes,empty_inter,measureReal_empty,mul_zero,le_refl,and_self]


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! The price of missing every trial. The predicted chance of
success can vary from row to row and have predictable errors. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : ℕ → Cells Ω} {E S B : Set Ω} {C : Cells Ω} {a b τ D η : ℝ} {N : ℕ}
    {f : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
variable {F : Cells Ω} {g r : Ω → ℝ}

theorem single (mS : MeasurableSet S) (pt : 0 < τ) (le : τ ≤ 1)
    (fresh : F.Known g) (old : C.Known r) (hg : ∀ x, g x ∈ Icc 0 1)
    (low : ∀ x, τ ≤ forecast μ C g x + r x)
    (lost : ∀ x ∈ S, g x = 0) :
    μ.real S * (3*τ^2/32) ≤ (τ/8)*(∫ x in S, r x ∂μ) + Forecast.price μ F C S * Real.log 2 := by
  have bound : |-(τ/8)| ≤ 1/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have cost := tilt_cost μ (C:=C) mS fresh hg bound
  have zero : (∫ x in S, g x ∂μ) = 0 := by
    rw [setIntegral_congr_fun mS (show Set.EqOn g (fun _ => (0:ℝ)) S from lost)]
    exact integral_zero _ _
  have fi := ((Forecast.known μ C g).integrable μ).integrableOn (s:=S)
  have ri := (old.integrable μ).integrableOn (s:=S)
  have avg := integral_mono (integrable_const τ) (fi.add ri)
    (show ∀ x, τ ≤ forecast μ C g x + r x from low)
  simp only [Pi.add_apply] at avg
  rw [integral_add fi ri,setIntegral_const,smul_eq_mul,←weighted] at avg
  rw [←weighted] at zero
  linarith only [cost,congrArg (fun x => τ*x) zero,mul_le_mul_of_nonneg_left avg pt.le]


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! Uniform absolute continuity costs one truncation for all
conditional tests. This gives a predictable bad set independent
of the choice of test. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : ℕ → Cells Ω} {E S B : Set Ω} {C : Cells Ω} {a b τ D η : ℝ} {N : ℕ}
    {f : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
variable (ν : Measure Ω) [IsProbabilityMeasure ν]

theorem budget (C : Cells Ω) (pa : 0 < a) (pd : 0 < D)
    (control : ∀ A, MeasurableSet A → ν.real A ≤ D*μ.real A + a*η/2)
    (small : D*τ ≤ a/2) : μ.real (bad μ ν C a τ) ≤ η := by
  obtain ⟨A,ma,each⟩ := elect μ ν C a τ
  have low := Finset.sum_le_sum (s:=C.parts) (fun B hb => (each B hb).1)
  have high := Finset.sum_le_sum (s:=C.parts) (fun B hb => (each B hb).2)
  have m := (decided μ ν C a τ).meas
  rw [←Finset.mul_sum,C.mass_sum μ m,C.mass_sum ν ma] at low
  rw [←Finset.mul_sum,C.mass_sum μ ma,C.mass_sum μ m] at high
  apply le_of_mul_le_mul_left _ pa
  linarith only [low,control A ma,mul_le_mul_of_nonneg_left high pd.le,
    mul_le_mul_of_nonneg_right small (show 0 ≤ μ.real (bad μ ν C a τ) from measureReal_nonneg)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem positive {x : Ω} (hx : x ∉ bad μ ν C a τ) : 0 < μ.real (C.atPoint x) := by
  by_contra! h
  have eq := le_antisymm h measureReal_nonneg
  exact hx ⟨∅,MeasurableSet.empty,by simp [eq],by simp [eq]⟩

def penalty (C : Cells Ω) (a τ : ℝ) := (bad μ ν C a τ).indicator (fun _ => τ)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem predictable (C : Cells Ω) (a τ : ℝ) : C.Known (penalty μ ν C a τ) := by
  intro x y hy
  by_cases hx : x ∈ bad μ ν C a τ
  · rw [penalty,indicator_of_mem (decided μ ν C a τ x hx hy),indicator_of_mem hx]
  rw [penalty,indicator_of_notMem ((decided μ ν C a τ).compl x hx hy),indicator_of_notMem hx]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem penalty_nn (C : Cells Ω) (a : ℝ) (pt : 0 < τ) (x : Ω) : 0 ≤ penalty μ ν C a τ x :=
  indicator_nonneg (fun _ _ => pt.le) _

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem average (le : μ.real (bad μ ν C a τ) ≤ η) (pt : 0 < τ) :
    (∫ x, penalty μ ν C a τ x ∂μ) ≤ η*τ := by
  rw [penalty,integral_indicator (decided _ _ _ _ _).meas,setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right le pt.le


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! Sum the local miss costs exactly and pay at most the log
probability of the final exceptional event. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : ℕ → Cells Ω} {E S B : Set Ω} {C : Cells Ω} {a b τ D η : ℝ} {N : ℕ}
    {f : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}

structure Trials (P : ℕ → Cells Ω) (e f : ℕ → Ω → ℝ) (τ : ℝ) : Prop where
  next : ∀ i, (P (i+1)).refines (P i)
  fresh : ∀ i, (P (i+1)).Known (f i)
  old : ∀ i, (P i).Known (e i)
  unit : ∀ i x, f i x ∈ Icc 0 1
  low : ∀ i x, τ ≤ forecast μ (P i) (f i) x + e i x

theorem Trials.cost (t : Trials μ P e f τ) (mS : MeasurableSet S) (pt : 0 < τ) (le : τ ≤ 1)
    (lost : ∀ i < N, ∀ x ∈ S, f i x = 0) :
    μ.real S * (N*(3*τ^2/32)) ≤
      (τ/8)*(∫ x in S, Excision.total e N x ∂μ) + Forecast.price μ (P N) (P 0) S * Real.log 2 := by
  have initial (i : ℕ) : (P i).refines (P 0) := by
    induction i with
    | zero => exact fun _ => Subset.rfl
    | succ i ih => exact (t.next i).trans ih
  induction N with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,Excision.total,Finset.range_zero,Finset.sum_empty,
      integral_zero,zero_add]
    exact mul_nonneg (price_nn μ _ _ mS) log_two_pos.le
  | succ N ih =>
    have high := single μ mS pt le (t.fresh N) (t.old N) (t.unit N) (t.low N)
      (lost _ (Nat.lt_succ_self N))
    have past := ih (fun i hi => lost i (Nat.lt_succ_of_lt hi))
    have it : Integrable (Excision.total e N) μ :=
      integrable_finset_sum _ (fun i _ => (t.old i).integrable μ)
    have eq : (∫ x in S, Excision.total e (N+1) x ∂μ) =
        (∫ x in S, Excision.total e N x ∂μ) + ∫ x in S, e N x ∂μ := by
      simp only [Excision.total,Finset.sum_range_succ]
      exact integral_add it.integrableOn ((t.old N).integrable μ).integrableOn
    rw [eq,Nat.cast_succ,price_add μ S (t.next N) (initial N)]
    linarith only [past,high]

def exponent (τ : ℝ) := (τ^2/64) / Real.log 2

theorem exponent_pos (pt : 0 < τ) : 0 < exponent τ := div_pos (by positivity) log_two_pos

theorem Trials.miss (t : Trials μ P e f τ) (mS : MeasurableSet S)
    (blank : univ ∈ (P 0).parts) (pt : 0 < τ) (le : τ ≤ 1) (pn : 0 < N)
    (small : ∀ x ∈ S, Excision.total e N x ≤ τ*N/2)
    (lost : ∀ i < N, ∀ x ∈ S, f i x = 0) :
    μ.real S ≤ tolerance (exponent τ*N) := by
  by_contra! high
  have big : tolerance (exponent τ*N) * μ.real univ < μ.real S := by
    rw [probReal_univ,mul_one]
    exact high
  have budget := Excision.conditioning μ mS blank (subset_univ S) big (P N)
  have kn := Excision.total_known t.next t.old N
  have low := setIntegral_mono_on (kn.integrable μ).integrableOn
    (integrable_const _) mS small
  rw [setIntegral_const,smul_eq_mul] at low
  have tight := mul_le_mul_of_nonneg_right budget log_two_pos.le
  rw [exponent,mul_assoc (μ.real S),mul_right_comm (_/_) (N:ℝ),div_mul_cancel₀ _ log_two_pos.ne'] at tight
  have live := (tolerance_pos _).trans high
  have pos : 0 < μ.real S * N * τ^2 := by positivity
  linarith only [pos,t.cost μ mS pt le lost,tight,mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ τ/8)]


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! A multiplicative lower bound for an event on every comparison
row yields an additive predictable lower bound in the actual law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : ℕ → Cells Ω} {E S B : Set Ω} {C : Cells Ω} {a b τ D η : ℝ} {N : ℕ}
    {f : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
variable (ν : Measure Ω)

def flag (E : Set Ω) := E.indicator (fun _ => (1:ℝ))

omit [MeasurableSpace Ω] in
theorem flag_unit (E : Set Ω) (x : Ω) : flag E x ∈ Icc (0:ℝ) 1 := by
  by_cases h : x ∈ E <;> simp [flag,h]

theorem flag_known (h : fixed C E) : C.Known (flag E) := by
  intro x y hy
  by_cases hx : x ∈ E
  · rw [flag,indicator_of_mem (h x hx hy),indicator_of_mem hx]
  rw [flag,indicator_of_notMem (h.compl x hx hy),indicator_of_notMem hx]

omit [IsProbabilityMeasure μ] in
theorem chance (me : MeasurableSet E)
    (input : ∀ B ∈ C.parts, a*μ.real B ≤ ν.real (E ∩ B)) (x : Ω) :
    τ ≤ forecast μ C (flag E) x + penalty μ ν C a τ x := by
  by_cases hx : x ∈ bad μ ν C a τ
  · rw [penalty,indicator_of_mem hx]
    exact le_add_of_nonneg_left (div_nonneg
      (integral_nonneg (fun y => (flag_unit E y).1)) measureReal_nonneg)
  rw [penalty,indicator_of_notMem hx,add_zero]
  have pos := positive μ ν hx
  have big : τ * μ.real (C.atPoint x) < μ.real (E ∩ C.atPoint x) :=
    lt_of_not_ge (fun low => hx ⟨E,me,input _ (C.finite.mem_toFinset.mpr (mem_range_self x)),low⟩)
  rw [Forecast.forecast,Step.mean,le_div_iff₀ pos,flag,setIntegral_indicator me,
    setIntegral_const,smul_eq_mul,mul_one,inter_comm]
  exact big.le


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! Exponential control of misses for all possible adaptive test
sequences on a common restriction. The comparison laws only have
to be uniformly absolutely continuous relative to the actual law. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P : ℕ → Cells Ω} {E S B : Set Ω} {C : Cells Ω} {a b τ D η : ℝ} {N : ℕ}
    {f : ℕ → Ω → ℝ} {e : ℕ → Ω → ℝ}
variable (ν : ℕ → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]

def testable (P : ℕ → Cells Ω) (a : ℝ) (E : ℕ → Set Ω) :=
  ∀ i, fixed (P (i+1)) (E i) ∧ ∀ B ∈ (P i).parts, a*μ.real B ≤ (ν i).real (E i ∩ B)

def shared (P : ℕ → Cells Ω) (a η : ℝ) :=
  ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∃ G, fixed (P N) G ∧ μ.real Gᶜ ≤ η ∧
    ∀ E, testable μ ν P a E → ∀ S, MeasurableSet S → S ⊆ G →
      (∀ i < N, ∀ x ∈ S, x ∉ E i) → μ.real S ≤ tolerance (c*N)

theorem share (nest : ∀ i, (P (i+1)).refines (P i)) (zero : univ ∈ (P 0).parts)
    (pa : 0 < a) (pd : 0 < D)
    (control : ∀ i S, MeasurableSet S → (ν i).real S ≤ D*μ.real S + a*(η/2)/2) :
    shared μ ν P a η := by
  let τ := min 1 ((a/2)/D)
  have pt : 0 < τ := lt_min zero_lt_one (div_pos (half_pos pa) pd)
  have small : D*τ ≤ a/2 := by
    rw [mul_comm]
    exact (le_div_iff₀ pd).mp (min_le_right _ _)
  let e i := penalty μ (ν i) (P i) a τ
  have old (i : ℕ) : (P i).Known (e i) := predictable _ _ _ _ _
  have nn (i : ℕ) (x) : 0 ≤ e i x := penalty_nn _ _ _ _ pt x
  have cheap (i) : (∫ x, e i x ∂μ) ≤ η/2*τ :=
    average μ _ (budget μ (ν i) (P i) pa pd (control i) small) pt
  refine ⟨exponent τ,exponent_pos pt,fun N pn => ?_⟩
  have known := Excision.total_known nest old N
  have cost : (∫ x, Excision.total e N x ∂μ) ≤ η*(τ*N/2) := by
    unfold Excision.total
    rw [integral_finset_sum _ (fun i _ => (old i).integrable μ)]
    refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => cheap i)).trans_eq ?_
    rw [Finset.card_range,nsmul_eq_mul]
    ring
  refine ⟨_,Excision.recorded known (τ*N/2),
    Excision.retained μ known nn cost (by positivity),?_⟩
  intro E works S ms inc miss
  have t : Trials μ P e (fun i => flag (E i)) τ :=
    ⟨nest,fun i => flag_known (works i).1,old,fun _ => flag_unit _,
      fun i => chance μ (ν i) (works i).1.meas (works i).2⟩
  exact t.miss μ ms zero pt (min_le_left _ _) pn (fun _ hx => inc hx)
    (fun i hi x hx => indicator_of_notMem (miss i hi x hx) _)


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! A trial may depend on the whole prefix. Under the independent
comparison cut, each such row has the original future available. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
open Independent
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {a τ η : ℝ} {k n N : ℕ} {x y : Path A} {E B : Set (Path A)}

omit [Nonempty A] in
theorem nested (le : k ≤ n) : (words A n).refines (words A k) := by
  intro x y hy
  change block 0 n y = block 0 n x at hy
  exact show block 0 k y = block 0 k x from funext fun i =>
    congrFun hy ⟨i.val,i.isLt.trans_le le⟩

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem joined (same : block 0 k y = block 0 k x) (z : Path A) (n : ℕ) :
    block 0 n (joinAt k (y,z)) = block 0 n (joinAt k (x,z)) := by
  funext i
  simp only [MobiusOverlaps.Cuts.block,joinAt,splice]
  split
  · have le : i.val < k := by omega
    simpa only [MobiusOverlaps.Cuts.block,zero_add] using congrFun same ⟨i.val,le⟩
  rfl

omit [Nonempty A] in
theorem insert (fresh : fixed (words A n) E)
    (use : ∀ x, ∃ S, a ≤ p.law.real S ∧ ∀ z ∈ S, joinAt k (x,z) ∈ E)
    (hb : B ∈ (words A k).parts) :
    a*p.law.real B ≤ (glue k p.law p.law).real (E ∩ B) := by
  obtain ⟨x,hx⟩ := (words A k).represented hb
  obtain ⟨S,large,good⟩ := use x
  have sub : B ×ˢ S ⊆ joinAt k ⁻¹' (E ∩ B) := by
    rintro ⟨y,z⟩ ⟨hy,hz⟩
    rw [←hx] at hy
    have same : block 0 k y = block 0 k x := hy
    refine ⟨fresh _ (good z hz) (joined same z n),?_⟩
    rw [←hx]
    exact (front_block k y z).trans same
  rw [glue,Measure.real,Measure.real,Measure.map_apply (measurable_joinAt _)
    (fresh.meas.inter ((words A k).part_meas hb))]
  have le := measureReal_mono sub (measure_ne_top (p.law.prod p.law) _)
  rw [Measure.real,Measure.prod_prod,ENNReal.toReal_mul] at le
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left large measureReal_nonneg).trans le


end Visit
end CutOverlaps.Dictionary.MetricCode
end

/-! Every test with a positive chance on a freshly appended tail
is hit exponentially often in the following sense. On one common
high-probability event, the mass avoiding the first N tests decays
exponentially, uniformly over all adaptive finite-width tests. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells
namespace Visit
open Forecast
open Independent
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] (p : Process A) {a τ η : ℝ} {k n N : ℕ} {x y : Path A} {E B : Set (Path A)}

def trial (b : ℕ) (a : ℝ) (E : ℕ → Set (Path A)) :=
  ∀ i, fixed (words A (b*(i+1))) (E i) ∧
    ∀ x, ∃ S, a ≤ p.law.real S ∧ ∀ z ∈ S, joinAt (b*i) (x,z) ∈ E i

theorem root : univ ∈ (words A 0).parts := by
  let x : Path A := Classical.ofNonempty
  refine (words A 0).finite.mem_toFinset.mpr ⟨x,?_⟩
  exact eq_univ_of_forall fun y => (show block 0 0 y = block 0 0 x from
    funext fun i => Fin.elim0 i)

theorem independent (pa : 0 < a) (ph : 0 < η) (b : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 0 < N → ∃ G, fixed (words A (b*N)) G ∧
      p.law.real Gᶜ ≤ η ∧ ∀ E, trial p b a E → ∀ S, MeasurableSet S → S ⊆ G →
        (∀ i < N, ∀ x ∈ S, x ∉ E i) → p.law.real S ≤ tolerance (c*N) := by
  have pe : 0 < a*(η/2)/2 := half_pos (mul_pos pa (half_pos ph))
  obtain ⟨D,big,cap⟩ := p.one_cut (fun i : ℕ => (↑(b*i):ℤ)) _ pe
  let P (i : ℕ) := words A (b*i)
  let ν (i : ℕ) := glue (b*i) p.law p.law
  have nest (i) : (P (i+1)).refines (P i) := nested (Nat.mul_le_mul_left _ (Nat.le_succ i))
  have zero : univ ∈ (P 0).parts := by
    unfold P
    rw [Nat.mul_zero]
    exact root
  have pd := zero_lt_one.trans_le big
  have control (i S) (ms : MeasurableSet S) : (ν i).real S ≤ D*p.law.real S + a*(η/2)/2 := by
    unfold ν
    rw [glue_joint]
    exact (cap i).event pd.le pe.le ms
  obtain ⟨c,pc,use⟩ := share p.law ν nest zero pa pd control
  refine ⟨c,pc,fun N pn => ?_⟩
  obtain ⟨G,fixed,large,ok⟩ := use N pn
  refine ⟨G,fixed,large,fun E test => ok E ?_⟩
  exact fun i => ⟨(test i).1,fun _ hb => insert p (test i).1 (test i).2 hb⟩


end Visit
end CutOverlaps.Dictionary.MetricCode
end
