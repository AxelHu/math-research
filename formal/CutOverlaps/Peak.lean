import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! A maximal estimate for nonnegative observable averages. The proof applies
to any probability-preserving map and uses the recursion for the
positive maximum of partial sums, including the empty sum. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CutOverlaps

variable {X : Type*}

def bit (S : Set X) : X → ℝ := S.indicator 1

theorem bit_nonneg (S : Set X) (x : X) : 0 ≤ bit S x := by
  by_cases h : x ∈ S <;> simp [bit,h]

theorem bit_le_one (S : Set X) (x : X) : bit S x ≤ 1 := by
  by_cases h : x ∈ S <;> simp [bit,h]

theorem bit_preimage {Y : Type*} (T : Y → X) (S : Set X) (y : Y) :
    bit (T ⁻¹' S) y = bit S (T y) := by
  by_cases h : T y ∈ S <;> simp [bit,h]

def peak (T : X → X) (f : X → ℝ) : ℕ → X → ℝ
  | 0 => fun _ => 0
  | n+1 => fun x => max 0 (f x + peak T f n (T x))

theorem peak_nonneg (T : X → X) (f : X → ℝ) (n : ℕ) (x : X) :
    0 ≤ peak T f n x := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem peak_mono (T : X → X) (f : X → ℝ) (x : X) :
    Monotone (fun n => peak T f n x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => exact peak_nonneg T f _ x
  | succ n ih =>
    exact max_le_max le_rfl (add_le_add le_rfl (ih (T x)))

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {f : X → ℝ} {S : Set X}

theorem bit_measurable (h : MeasurableSet S) : Measurable (bit S) :=
  measurable_const.indicator h

theorem bit_integrable (μ : Measure X) [IsProbabilityMeasure μ] (h : MeasurableSet S) :
    Integrable (bit S) μ := (integrable_const (1:ℝ)).indicator h

theorem bit_mean (μ : Measure X) (h : MeasurableSet S) :
    (∫ x, bit S x ∂μ) = μ.real S := integral_indicator_one h

omit [IsProbabilityMeasure μ] in
theorem mean_preserved (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) :
    (∫ x, f (T x) ∂μ) = ∫ x, f x ∂μ := by
  have a : AEStronglyMeasurable f (μ.map T) := by
    rw [hT.map_eq]
    exact hf.aestronglyMeasurable
  rw [←integral_map hT.measurable.aemeasurable a,hT.map_eq]

theorem peak_integrable (hT : MeasurePreserving T μ μ) (hf : Integrable f μ) (n : ℕ) :
    Integrable (peak T f n) μ := by
  induction n with
  | zero => exact integrable_const _
  | succ n ih =>
    exact (integrable_const (0:ℝ)).sup (hf.add (hT.integrable_comp_of_integrable ih))

theorem peak_measurable (hT : Measurable T) (hf : Measurable f) (n : ℕ) :
    Measurable (peak T f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_const.max (hf.add (ih.comp hT))

def crosses (T : X → X) (f : X → ℝ) (a : ℝ) (n : ℕ) : Set X :=
  {x | 0 < peak T (fun y => f y - a) (n+1) x}

theorem crosses_measurable (hT : Measurable T) (hm : Measurable f)
    (a : ℝ) (n : ℕ) : MeasurableSet (crosses T f a n) :=
  measurableSet_lt measurable_const
    (peak_measurable hT (hm.sub measurable_const) (n+1))

theorem finite_weak (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (a : ℝ) (n : ℕ) : a * μ.real (crosses T f a n) ≤ (∫ x, f x ∂μ) := by
  let g := fun x => f x - a
  let M := peak T g (n+1)
  let B := crosses T f a n
  have hM := peak_integrable hT (hi.sub (integrable_const a)) (n+1)
  have hB := crosses_measurable hT.measurable hm a n
  have hp : ∀ x, M x + a * bit B x ≤ f x + M (T x) := by
    intro x
    by_cases hx : x ∈ B
    · have e : bit B x = 1 := by simp [bit,hx]
      rw [e,mul_one]
      have pos : 0 < max 0 (g x + peak T g n (T x)) := hx
      have live : 0 < g x + peak T g n (T x) := (lt_max_iff.mp pos).resolve_left (lt_irrefl _)
      have eq : M x = f x - a + peak T g n (T x) := max_eq_right live.le
      rw [eq]
      have le : peak T g n (T x) ≤ M (T x) := peak_mono T g (T x) (Nat.le_succ _)
      linarith only [le]
    · have e : bit B x = 0 := by simp [bit,hx]
      rw [e,mul_zero,add_zero]
      have le : M x ≤ 0 := le_of_not_gt hx
      exact le.trans (add_nonneg (hn x) (peak_nonneg _ _ _ _))
  have b := bit_integrable μ hB
  have i : Integrable (fun x => M (T x)) μ := hT.integrable_comp_of_integrable hM
  have j : Integrable M μ := hM
  have z := integral_mono (j.add (b.const_mul a)) (hi.add i) hp
  simp only [Pi.add_apply,integral_add j (b.const_mul a),integral_add hi i,
    integral_const_mul,bit_mean μ hB,mean_preserved hT j] at z
  linarith only [z]

def exceptionalAverage (T : X → X) (f : X → ℝ) (a : ℝ) :=
  ⋃ n, crosses T f a n

theorem average_measurable (hT : Measurable T) (hm : Measurable f) (a : ℝ) :
    MeasurableSet (exceptionalAverage T f a) :=
  MeasurableSet.iUnion (crosses_measurable hT hm a)

theorem maximal_cover (hT : MeasurePreserving T μ μ) (hm : Measurable f)
    (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 0 < a) : μ.real (exceptionalAverage T f a) ≤ (∫ x, f x ∂μ) / a := by
  have mono : Monotone (crosses T f a) := by
    intro n m h x hx
    exact lt_of_lt_of_le hx (peak_mono T (fun y => f y - a) x (Nat.succ_le_succ h))
  have e : μ (exceptionalAverage T f a) ≤ ENNReal.ofReal ((∫ x, f x ∂μ) / a) := by
    rw [exceptionalAverage,mono.measure_iUnion]
    refine iSup_le fun n => ?_
    have b := (le_div_iff₀ ha).mpr (by
      rw [mul_comm]
      exact finite_weak hT hm hi hn a n : μ.real (crosses T f a n) * a ≤ (∫ x, f x ∂μ))
    have d := ENNReal.ofReal_le_ofReal b
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at d
  have d := ENNReal.toReal_mono ENNReal.ofReal_ne_top e
  rwa [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg hn) ha.le)] at d

omit [MeasurableSpace X] in
theorem sum_le_peak (T : X → X) (f : X → ℝ) (C : ℝ) (n : ℕ) (x : X) :
    (∑ i ∈ Finset.range n, f (T^[i] x)) - (n:ℝ)*C ≤ peak T (fun y => f y - C) n x := by
  induction n generalizing x with
  | zero => simp [peak]
  | succ n ih =>
    rw [peak,Finset.sum_range_succ']
    refine le_trans ?_ (le_max_right _ _)
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, Nat.cast_succ]
    linarith only [ih (T x)]

theorem maximal_weak {F : X → ℝ} (hT : MeasurePreserving T μ μ)
    (hm : Measurable F) (hi : Integrable F μ) (hn : ∀ x, 0 ≤ F x)
    {C : ℝ} (hC : 0 < C) :
    μ.real {x | ∃ n : ℕ, 0 < n ∧ (n:ℝ)*C < ∑ i ∈ Finset.range n, F (T^[i] x)}
      ≤ (∫ x, F x ∂μ) / C := by
  refine le_trans (measureReal_mono ?_) (maximal_cover hT hm hi hn hC)
  rintro x ⟨n,hn',e⟩
  cases n with
  | zero => exact (lt_irrefl _ hn').elim
  | succ m => exact mem_iUnion.mpr ⟨m,lt_of_lt_of_le (sub_pos.mpr e)
      (sum_le_peak T F C (m+1) x)⟩

end CutOverlaps
