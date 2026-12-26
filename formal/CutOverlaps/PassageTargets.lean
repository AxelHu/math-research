import CutOverlaps.PassageEndpoints
import Mathlib.MeasureTheory.Measure.Regular

/-! Half-line coordinates and the rotation of a finite prefix. A retained block read just before the next gap has its ordinary stationary marginal. -/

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

def later (n : ℕ) (y : Stream A) : Stream A := fun i => y (i+n)

def first (n : ℕ) (y : Stream A) : Word A n := fun i => y i.val

def recent (n : ℕ) (y : Stream A) : Word A n := fun i => y (n-1-i.val)

def turn (U : A → K) (n : ℕ) (y : Stream A) := ((List.ofFn (first n y)).map U).prod

theorem first_m (n : ℕ) : Measurable (first (A := A) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)

theorem recent_m (n : ℕ) : Measurable (recent (A := A) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (n-1-i.val))

theorem later_m (n : ℕ) : Measurable (later (A := A) n) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (i+n))

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem turn_m [Countable A] [MeasurableSingletonClass A] (U : A → K) (n : ℕ) :
    Measurable (turn U n) := by
  have m : Measurable (fun w : Word A n => ((List.ofFn w).map U).prod) :=
    measurable_of_countable _
  exact m.comp (first_m _)

omit [MeasurableSpace A] [MetricSpace K] [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
theorem turn_path (U : A → K) (n : ℕ) (x : Path A) : turn U n (future x) = R U n x := by
  have h : first n (future x) = fun i : Fin n => x i.val :=
    funext (fun i => future_at x i.val)
  rw [turn,h]
  rfl

omit [MeasurableSpace A] in
theorem later_path (n : ℕ) (x : Path A) :
    later n (future x) = future (shift n x) := by
  funext i
  simp only [later,future_at,shift,Nat.cast_add]

omit [MeasurableSpace A] in
theorem recent_path (n : ℕ) (x : Path A) :
    recent n (past (shift n x)) = first n (future x) := by
  funext i
  change x ((-((n-1-i.val:ℕ):ℤ)-1)+n) = future x i.val
  rw [future_at]
  congr 1
  omega

theorem past_law (p : Law A) : p.μ.map past = p.pair.fst := by
  rw [Law.pair,Measure.fst,Measure.map_map measurable_fst (CommonStates.Process.m_cut _)]
  rfl

theorem future_law (p : Law A) : p.μ.map future = p.pair.snd := by
  rw [Law.pair,Measure.snd,Measure.map_map measurable_snd (CommonStates.Process.m_cut _)]
  rfl

theorem block_law (p : Law A) (n : ℕ) :
    p.pair.fst.map (recent n) = p.pair.snd.map (first n) := by
  rw [←past_law,←future_law,Measure.map_map (recent_m _) past_m,Measure.map_map (first_m _) future_m]
  nth_rw 1 [←(p.moves n).map_eq]
  rw [Measure.map_map ((recent_m _).comp past_m) (measurable_shift _)]
  exact congrArg (fun f => p.μ.map f) (funext (recent_path n))

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! Under a boundary-null assumption for one specified measure, construct continuous upper and lower tests with a small integral gap for that measure. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

theorem continuous_bracket (μ : Measure X) [IsProbabilityMeasure μ]
    {D : Set X} (null : μ (frontier D) = 0) {δ : ℝ} (pos : 0 < δ) :
    ∃ f g : X → ℝ, Continuous f ∧ Continuous g ∧
      (∀ x, f x ∈ Icc 0 1) ∧ (∀ x, g x ∈ Icc 0 1) ∧
      f ≤ Bridge.bit D ∧ Bridge.bit D ≤ g ∧
      (∫ x, g x ∂μ) - (∫ x, f x ∂μ) < δ := by
  obtain ⟨O,cover,op,small⟩ := (frontier D).exists_isOpen_lt_of_lt _
    (null.trans_lt (ENNReal.ofReal_pos.mpr pos))
  rw [frontier_eq_closure_inter_closure] at cover
  have dis : Disjoint (closure Dᶜ) (closure D \ O) :=
    disjoint_left.mpr (fun _ a b => b.2 (cover ⟨b.1,a⟩))
  have dis' : Disjoint (closure Dᶜ \ O) (closure D) :=
    disjoint_left.mpr (fun _ a b => a.2 (cover ⟨b,a.1⟩))
  obtain ⟨f,f₀,f₁,u⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure (isClosed_closure.sdiff op) dis
  obtain ⟨g,g₀,g₁,v⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_closure.sdiff op) isClosed_closure dis'
  refine ⟨f,g,f.continuous,g.continuous,u,v,?_,?_,?_⟩
  · intro x
    by_cases hx : x ∈ D
    · rw [Bridge.bit,indicator_of_mem hx]
      exact (u x).2
    rw [Bridge.bit,indicator_of_notMem hx,f₀ (subset_closure hx)]
    exact le_rfl
  · intro x
    by_cases hx : x ∈ D
    · rw [Bridge.bit,indicator_of_mem hx,g₁ (subset_closure hx)]
      exact le_rfl
    rw [Bridge.bit,indicator_of_notMem hx]
    exact (v x).1
  have i := Bridge.unit_int (μ := μ) f.continuous.measurable (fun x => unit_abs (u x))
  have k := Bridge.unit_int (μ := μ) g.continuous.measurable (fun x => unit_abs (v x))
  have upper : (fun x => g x - f x) ≤ Bridge.bit O := by
    intro x
    change g x - f x ≤ O.indicator (fun _ => (1:ℝ)) x
    by_cases ox : x ∈ O
    · rw [indicator_of_mem ox]
      exact (sub_le_self _ (u x).1).trans (v x).2
    rw [indicator_of_notMem ox]
    by_cases hx : x ∈ D
    · rw [f₁ ⟨subset_closure hx,ox⟩,g₁ (subset_closure hx)]
      simp
    rw [g₀ ⟨subset_closure hx,ox⟩,f₀ (subset_closure hx)]
    simp
  have close := integral_mono (k.sub' i)
    (Bridge.unit_int (Bridge.bit_m op.measurableSet) (Bridge.bit_abs O)) upper
  rw [integral_sub k i,Bridge.bit,integral_indicator_const _ op.measurableSet,smul_eq_mul,
    mul_one] at close
  exact close.trans_lt (ENNReal.toReal_lt_of_lt_ofReal small)

end CutOverlaps.History.Junction.Rotor
end

/-! An open target that meets a limiting coset contains a continuous test of positive average. The weighted discrepancy controls the exceptional set of ends on which the target receives little mass. -/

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
variable {O : Set K} {φ : K → ℝ} {δ : ℝ}

omit [MeasurableSpace A] in
theorem minorant (ν : Measure (N U)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (op : IsOpen O) (hit : ∃ t : N U, (U a)^n * t.val ∈ O) :
    ∃ φ : K → ℝ, Continuous φ ∧ (∀ x, φ x ∈ Icc 0 1) ∧
      (∀ x, x ∉ O → φ x = 0) ∧ 0 < ∫ r, φ r ∂phaseLaw U a ν n := by
  obtain ⟨t,ht⟩ := hit
  obtain ⟨f,h₀,h₁,b⟩ := exists_continuous_zero_one_of_isClosed
    op.isClosed_compl (isClosed_singleton (x := (U a)^n*t.val))
    (disjoint_singleton_right.mpr (notMem_compl_iff.mpr ht))
  refine ⟨f,f.continuous,b,fun x hx => h₀ hx,?_⟩
  rw [phaseLaw,integral_map (phase_m U a n).aemeasurable f.continuous.measurable.aestronglyMeasurable]
  letI : CompactSpace (N U) := isCompact_iff_compactSpace.mp (closed U).isCompact
  have cont : Continuous (fun u : N U => f ((U a)^n * u.val)) :=
    f.continuous.comp (continuous_const.mul continuous_subtype_val)
  have eq : f ((U a)^n * t.val) = 1 := h₁ (mem_singleton _)
  exact cont.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _)
    (fun u => (b _).1) (x := t) (eq.trans_ne one_ne_zero)

omit [Group K] [IsTopologicalGroup K] [CompactSpace K] in
theorem minorant_le (μ : Measure K) [IsFiniteMeasure μ] (op : IsOpen O)
    (c : Continuous φ) (b : ∀ x, φ x ∈ Icc 0 1) (z : ∀ x, x ∉ O → φ x = 0) :
    (∫ x, φ x ∂μ) ≤ μ.real O := by
  have u : φ ≤ O.indicator (fun _ => (1:ℝ)) := by
    intro x
    by_cases hx : x ∈ O
    · rw [indicator_of_mem hx]
      exact (b x).2
    rw [indicator_of_notMem hx,z x hx]
  have k := integral_mono (Bridge.unit_int (μ := μ) c.measurable (fun x => unit_abs (b x)))
    ((integrable_const _).indicator op.measurableSet) u
  rwa [integral_indicator_const _ op.measurableSet,smul_eq_mul,mul_one] at k

namespace TwoEnds

omit [ν.IsHaarMeasure] in
theorem rare (h : TwoEnds p U a ν ρ e) (op : IsOpen O)
    (c : Continuous φ) (b : ∀ x, φ x ∈ Icc 0 1) (z : ∀ x, x ∉ O → φ x = 0)
    {j : ℕ → ℕ} (grow : Tendsto j atTop atTop) (pos : 0 < δ)
    (large : ∀ᶠ k in atTop, 2 * δ < ∫ r, φ r ∂phaseLaw U a ν (j k)) :
    Tendsto (fun k => (independent p).real {x | (ρ (j k) x).real O < δ})
      atTop (𝓝 0) := by
  have lim := ((h.small c).comp grow).div_const δ
  rw [zero_div] at lim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
    (Eventually.of_forall (fun _ => measureReal_nonneg))
  filter_upwards [large] with k hk
  let f := fun x => |(∫ r, φ r ∂ρ (j k) x) - ∫ r, φ r ∂phaseLaw U a ν (j k)|
  have it : Integrable f (independent p) :=
    ((h.eval_integrable (j k) c.measurable (fun r => unit_abs (b r))).sub' (integrable_const _)).abs
  have u : {x | (ρ (j k) x).real O < δ} ≤ᶠ[ae (independent p)] {x | δ ≤ f x} := by
    filter_upwards [h.finite (j k)] with x hx ex
    letI := hx
    have bound := (minorant_le (ρ (j k) x) op c b z).trans_lt ex
    change δ ≤ |(∫ r, φ r ∂ρ (j k) x) - ∫ r, φ r ∂phaseLaw U a ν (j k)|
    refine le_trans ?_ (neg_le_abs _)
    linarith only [hk,bound]
  rw [le_div_iff₀ pos,mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => abs_nonneg _)) it δ)
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae u)) pos.le

end TwoEnds

end CutOverlaps.History.Junction.Rotor
end

/-! Retaining the consecutive finite blocks and the final infinite future. The reference law is an iterated product of the exact stationary marginals and has no dependence on the gap lengths. -/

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

structure Blocks (A : Type*) where
  words : List (List A)

instance : MeasurableSpace (Blocks A) := ⊤
instance : MeasurableSingletonClass (Blocks A) := ⟨fun _ => trivial⟩
instance [Countable A] : Countable (Blocks A) := by
  apply Function.Injective.countable (f := Blocks.words)
  rintro ⟨x⟩ ⟨y⟩ e
  exact congrArg Blocks.mk e

abbrev Packet (A : Type*) := Blocks A × Stream A

def finish (y : Stream A) : Packet A := (⟨[]⟩,y)

def attach (n : ℕ) (z : Word A n × Packet A) : Packet A :=
  (⟨List.ofFn z.1 :: z.2.1.words⟩,z.2.2)

def collect (j l : ℕ → ℕ) : ℕ → ℕ → Stream A → Packet A
  | 0, _, y => finish y
  | n+1, i, y => attach (l i) (first (l i) y,
      collect j l n (i+1) (later (j i) (later (l i) y)))

def product (p : Law A) (l : ℕ → ℕ) : ℕ → ℕ → Measure (Packet A)
  | 0, _ => p.pair.snd.map finish
  | n+1, i => ((p.pair.snd.map (first (l i))).prod (product p l n (i+1))).map (attach (l i))

theorem finish_m : Measurable (finish (A := A)) := measurable_const.prodMk measurable_id

variable [Countable A] [MeasurableSingletonClass A]

theorem attach_m (n : ℕ) : Measurable (attach (A := A) n) := by
  let put := fun v : Word A n × Blocks A => Blocks.mk (List.ofFn v.1 :: v.2.words)
  exact ((measurable_of_countable put).comp
    (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd

theorem collect_m (j l : ℕ → ℕ) (n i : ℕ) : Measurable (collect (A := A) j l n i) := by
  induction n generalizing i with
  | zero => exact finish_m
  | succ n ih =>
    exact (attach_m _).comp ((first_m _).prodMk
      ((ih (i+1)).comp ((later_m _).comp (later_m _))))

instance product_probability (p : Law A) (l : ℕ → ℕ) (n i : ℕ) :
    IsProbabilityMeasure (product p l n i) := by
  induction n generalizing i with
  | zero =>
    rw [product]
    exact Measure.isProbabilityMeasure_map finish_m.aemeasurable
  | succ n ih =>
    haveI : IsProbabilityMeasure (p.pair.snd.map (first (l i))) :=
      Measure.isProbabilityMeasure_map (first_m _).aemeasurable
    haveI := ih (i+1)
    rw [product]
    exact Measure.isProbabilityMeasure_map (attach_m _).aemeasurable

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! For measurable weights between two continuous tests, the average discrepancy is bounded by the two continuous errors and the difference of the two moving coset averages. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable {X : Type*} [MeasurableSpace X]

theorem bracket_integrals {Y : Type*} [MeasurableSpace Y]
    (μ η : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure η]
    {f g u : Y → ℝ} (f_m : Measurable f) (g_m : Measurable g) (u_m : Measurable u)
    (f_b : ∀ x, f x ∈ Icc 0 1) (g_b : ∀ x, g x ∈ Icc 0 1) (u_b : ∀ x, u x ∈ Icc 0 1)
    (l : f ≤ u) (r : u ≤ g) :
    |(∫ x, u x ∂μ) - (∫ x, u x ∂η)| ≤
      |(∫ x, f x ∂μ) - (∫ x, f x ∂η)| + |(∫ x, g x ∂μ) - (∫ x, g x ∂η)| +
      ((∫ x, g x ∂η) - (∫ x, f x ∂η)) := by
  have lower (m : Measure Y) [IsFiniteMeasure m] : (∫ x, f x ∂m) ≤ ∫ x, u x ∂m :=
    integral_mono (Bridge.unit_int f_m (fun x => unit_abs (f_b x)))
      (Bridge.unit_int u_m (fun x => unit_abs (u_b x))) l
  have upper (m : Measure Y) [IsFiniteMeasure m] : (∫ x, u x ∂m) ≤ ∫ x, g x ∂m :=
    integral_mono (Bridge.unit_int u_m (fun x => unit_abs (u_b x)))
      (Bridge.unit_int g_m (fun x => unit_abs (g_b x))) r
  have b := abs_nonneg ((∫ x, f x ∂μ) - (∫ x, f x ∂η))
  have c := abs_nonneg ((∫ x, g x ∂μ) - (∫ x, g x ∂η))
  have d := neg_le_abs ((∫ x, f x ∂μ) - (∫ x, f x ∂η))
  have e := le_abs_self ((∫ x, g x ∂μ) - (∫ x, g x ∂η))
  exact abs_le.mpr ⟨by linarith only [lower μ,upper η,c,d],
    by linarith only [upper μ,lower η,b,e]⟩

namespace TwoEnds

variable [IsProbabilityMeasure ν] {f g u : K → ℝ}

omit [BorelSpace K] [IsProbabilityMeasure ν] in
theorem discrepancy_int (h : TwoEnds p U a ν ρ e)
    (m : Measurable f) (b : ∀ x, f x ∈ Icc 0 1) (n : ℕ) :
    Integrable (fun z => |(∫ x, f x ∂ρ n z) - (∫ x, f x ∂phaseLaw U a ν n)|)
      (independent p) :=
  ((h.eval_integrable n m (fun x => unit_abs (b x))).sub' (integrable_const _)).abs

theorem sandwich (h : TwoEnds p U a ν ρ e) (n : ℕ)
    (cf : Continuous f) (cg : Continuous g) (mu : Measurable u)
    (f_b : ∀ x, f x ∈ Icc 0 1) (g_b : ∀ x, g x ∈ Icc 0 1) (u_b : ∀ x, u x ∈ Icc 0 1)
    (l : f ≤ u) (r : u ≤ g) :
    discrepancy p U a ν ρ u n ≤
      discrepancy p U a ν ρ f n + discrepancy p U a ν ρ g n +
        ((∫ x, g x ∂phaseLaw U a ν n) - (∫ x, f x ∂phaseLaw U a ν n)) := by
  have i := h.discrepancy_int cf.measurable f_b n
  have k := h.discrepancy_int cg.measurable g_b n
  let b := (∫ x, g x ∂phaseLaw U a ν n) - (∫ x, f x ∂phaseLaw U a ν n)
  have c : (∫ _z, b ∂independent p) = b := by simp
  unfold discrepancy
  rw [←integral_add' i k]
  change _ ≤ _ + b
  conv_rhs => rhs; rw [←c]
  rw [←integral_add (i.add k) (integrable_const b)]
  refine integral_mono_ae (h.discrepancy_int mu u_b n)
    ((i.add k).add (integrable_const _)) ?_
  filter_upwards [h.finite n] with z hz
  letI := hz
  exact bracket_integrals _ _ cf.measurable cg.measurable mu f_b g_b u_b l r

end TwoEnds

end CutOverlaps.History.Junction.Rotor
end

/-! Simultaneous rotation targets at a common deterministic sequence of lengths. Each target that meets the normal subgroup receives zero offset, even when the other targets require shifts. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

variable {ι : Type*} [Fintype ι]

theorem union_small {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {B : ι → ℕ → Set X} (m : ∀ i k, MeasurableSet (B i k))
    (lim : ∀ i, Tendsto (fun k => μ.real (B i k)) atTop (𝓝 0)) :
    Tendsto (fun k => μ.real {x | ∀ i, x ∉ B i k}) atTop (𝓝 1) := by
  have a := tendsto_finset_sum Finset.univ (fun i _ => lim i)
  simp only [Finset.sum_const_zero] at a
  have u : Tendsto (fun k => μ.real (⋃ i, B i k)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
      (fun _ => measureReal_nonneg) (fun k => measureReal_iUnion_fintype_le (fun i => B i k))
  have eq (k : ℕ) : μ.real {x | ∀ i, x ∉ B i k} = 1 - μ.real (⋃ i, B i k) := by
    rw [←probReal_compl_eq_one_sub (MeasurableSet.iUnion (fun i => m i k))]
    congr 1
    ext x
    simp
  simp_rw [eq]
  simpa only [sub_zero] using u.const_sub 1

variable [CompactSpace K] [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem TwoEnds.targets (h : TwoEnds p U a ν ρ e)
    (gen : Dense (Subgroup.closure (range U) : Set K))
    (O : ι → Set K) (op : ∀ i, IsOpen (O i)) (ne : ∀ i, (O i).Nonempty) :
    ∃ (s : ι → ℕ) (j : ℕ → ℕ) (δ : ℝ), (∀ i, (O i ∩ N U).Nonempty → s i = 0) ∧
      Tendsto j atTop atTop ∧ 0 < δ ∧
      Tendsto (fun k => (independent p).real
        {z | ∀ i, δ ≤ (ρ (j k + s i) z).real (O i)}) atTop (𝓝 1) := by
  choose s zero hit using fun i => open_offset U a gen (op i) (ne i)
  obtain ⟨j,grow,near⟩ := return_powers U a
  choose φ c b vanish pos using fun i => minorant ν (op i) (hit i)
  let M := fun i => ∫ r, φ i r ∂phaseLaw U a ν (s i)
  have thin : ∀ᶠ δ : ℝ in 𝓝[>] (0:ℝ), ∀ i, 2 * δ < M i := by
    apply eventually_all.mpr
    intro i
    have bound : 0 < M i / 2 := half_pos (pos i)
    filter_upwards [(gt_mem_nhds bound).filter_mono nhdsWithin_le_nhds] with δ hδ
    linarith only [hδ]
  obtain ⟨δ,small,positive⟩ := (thin.and eventually_mem_nhdsWithin).exists
  refine ⟨s,j,δ,zero,grow,positive,?_⟩
  have enough (i : ι) :
      ∀ᶠ k in atTop, 2 * δ < ∫ r, φ i r ∂phaseLaw U a ν (j k + s i) := by
    have seq : Tendsto (fun k => angle U a ^ (j k + s i)) atTop
        (𝓝 (angle U a ^ s i)) := by
      simpa only [pow_add,one_mul] using near.mul_const (angle U a ^ s i)
    have f := phase_weak ν (j := fun k => j k + s i) seq (c i)
    rw [coset_power] at f
    exact f.eventually (lt_mem_nhds (small i))
  let B := fun i k => {z | (ρ (j k + s i) z).real (O i) < δ}
  have m (i : ι) (k : ℕ) : MeasurableSet (B i k) :=
    measurableSet_lt (h.measurable _ (O i) (op i).measurableSet).ennreal_toReal measurable_const
  have lim (i : ι) : Tendsto (fun k => (independent p).real (B i k)) atTop (𝓝 0) :=
    h.rare (op i) (c i) (b i) (vanish i)
      ((tendsto_add_atTop_nat _).comp grow) positive (enough i)
  simpa only [B,mem_setOf_eq,not_lt] using union_small m lim

end CutOverlaps.History.Junction.Rotor
end

/-! Combining errors across independent boundary coordinates. A subprobability multiplier can only decrease the remaining cost. -/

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

theorem section_bound {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {η : Measure Y} {ξ : Measure Z} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] [IsProbabilityMeasure ξ]
    {F : X × Y → ℝ} {G : X × Z → ℝ} {c δ : ℝ}
    (f : Integrable F (μ.prod η)) (g : Integrable G (μ.prod ξ))
    (u : ∀ x, |(∫ y, F (x,y) ∂η) - c * ∫ z, G (x,z) ∂ξ| ≤ δ) :
    |(∫ z, F z ∂μ.prod η) - c * ∫ z, G z ∂μ.prod ξ| ≤ δ := by
  rw [integral_prod _ f,integral_prod _ g,←integral_const_mul,
    ←integral_sub f.integral_prod_left (g.integral_prod_left.const_mul _)]
  simpa only [probReal_univ,mul_one] using bounded_integral (μ := μ) u

theorem triangle {a b c d u v w : ℝ} (first : |a - c*b| ≤ u)
    (second : |b - d*w| ≤ v) (small : c ∈ Icc 0 1) :
    |a - c*d*w| ≤ u + v := by
  rw [mul_assoc c d w]
  apply (abs_sub_le a (c*b) (c*(d*w))).trans
  apply add_le_add first
  rw [←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (unit_abs small)).trans second

variable [Countable A] [MeasurableSingletonClass A]

def attachPast (m : ℕ) (z : Stream A × Packet A) : Packet A :=
  attach m (recent m z.1,z.2)

theorem attachPast_m (m : ℕ) : Measurable (attachPast (A := A) m) :=
  (attach_m _).comp ((recent_m _).prodMap measurable_id)

theorem product_step (p : Law A) (l : ℕ → ℕ) (n i : ℕ) :
    product p l (n+1) i =
      (p.pair.fst.prod (product p l n (i+1))).map (attachPast (l i)) := by
  rw [product,←block_law]
  let ξ := product p l n (i+1)
  have eq : (p.pair.fst.map (recent (l i))).prod ξ =
      (p.pair.fst.prod ξ).map (Prod.map (recent (l i)) id) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map p.pair.fst ξ (recent_m (l i)) measurable_id
  rw [eq,Measure.map_map (attach_m _) ((recent_m _).prodMap measurable_id)]
  rfl

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! A deterministic array of measurable weights. The comparison factor is their product of moving Haar averages. The error is the sum of one-gap discrepancies. -/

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

structure Admissible (W : ℕ → K → ℝ) : Prop where
  measurable : ∀ i, Measurable (W i)
  unit : ∀ i r, W i r ∈ Icc 0 1

def value (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) : ℕ → ℕ → Stream A → ℝ
  | 0, _, _ => 1
  | n+1, i, y =>
    W i (turn U (j i) (later (l i) y)) *
      value U W j l n (i+1) (later (j i) (later (l i) y))

def factor (U : A → K) (a : A) (ν : Measure (N U)) (W : ℕ → K → ℝ)
    (j : ℕ → ℕ) (n i : ℕ) :=
  ∏ k ∈ Finset.range n, ∫ r, W (i+k) r ∂phaseLaw U a ν (j (i+k))

def error (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (ρ : ℕ → Bridge.Ends A → Measure K) (W : ℕ → K → ℝ) (j : ℕ → ℕ) (n i : ℕ) :=
  ∑ k ∈ Finset.range n, discrepancy p U a ν ρ (W (i+k)) (j (i+k))

omit [MeasurableSpace A] [BorelSpace K] in
theorem factor_next (U : A → K) (a : A) (ν : Measure (N U)) (W : ℕ → K → ℝ)
    (j : ℕ → ℕ) (n i : ℕ) :
    factor U a ν W j (n+1) i =
      (∫ r, W i r ∂phaseLaw U a ν (j i)) * factor U a ν W j n (i+1) := by
  rw [factor,Finset.prod_range_succ',Nat.add_zero,mul_comm]
  unfold factor
  congr 1
  refine Finset.prod_congr rfl ?_
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

omit [BorelSpace K] in
theorem error_next (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (ρ : ℕ → Bridge.Ends A → Measure K) (W : ℕ → K → ℝ) (j : ℕ → ℕ) (n i : ℕ) :
    error p U a ν ρ W j (n+1) i =
      discrepancy p U a ν ρ (W i) (j i) + error p U a ν ρ W j n (i+1) := by
  rw [error,Finset.sum_range_succ',Nat.add_zero,add_comm]
  unfold error
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [show i+(k+1) = i+1+k by omega]

theorem unit_product {x y : ℝ} (h : x ∈ Icc 0 1) (b : y ∈ Icc 0 1) : x*y ∈ Icc 0 1 :=
  ⟨mul_nonneg h.1 b.1,mul_le_one₀ h.2 b.1 b.2⟩

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] [MeasurableSpace A] in
theorem Admissible.value_unit (d : Admissible W) (U : A → K) (j l : ℕ → ℕ)
    (n i : ℕ) (y : Stream A) : value U W j l n i y ∈ Icc 0 1 := by
  induction n generalizing i y with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih => exact unit_product (d.unit i _) (ih (i+1) _)

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem Admissible.value_m [Countable A] [MeasurableSingletonClass A] (d : Admissible W)
    (U : A → K) (j l : ℕ → ℕ) (n i : ℕ) : Measurable (value U W j l n i) := by
  induction n generalizing i with
  | zero => exact measurable_const
  | succ n ih =>
    exact ((d.measurable i).comp ((turn_m U _).comp (later_m _))).mul
      ((ih (i+1)).comp ((later_m _).comp (later_m _)))

end Gaps

end CutOverlaps.History.Junction.Rotor
end

/-! One step of the left-to-right argument. Every later observation and every later weight is a function of the right end. A common test of both ends is kept throughout the step. -/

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

def Compared (p : Law A) (U : A → K) (a : A) (ν : Measure (N U))
    (ρ : ℕ → Bridge.Ends A → Measure K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n i : ℕ) :=
  ∀ F : Packet A → ℝ, Measurable F → (∀ z, F z ∈ Icc 0 1) →
    |(∫ y, value U W j l n i y * F (collect j l n i y) ∂p.pair.snd) -
      factor U a ν W j n i * ∫ z, F z ∂product p l n i| ≤ error p U a ν ρ W j n i

def both (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n i : ℕ)
    (F : Stream A × Packet A → ℝ) (z : Bridge.Ends A) :=
  value U W j l n i z.2 * F (z.1,collect j l n i z.2)

def inspect (U : A → K) (W : ℕ → K → ℝ) (j l : ℕ → ℕ) (n i : ℕ)
    (F : Stream A × Packet A → ℝ) (x : Path A) :=
  W i (R U (j i) x) * both U W j l n (i+1) F (Bridge.ends (j i) x)

variable [Countable A] [MeasurableSingletonClass A]
variable {F : Stream A × Packet A → ℝ}

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem Admissible.both_m (d : Admissible W) (U : A → K) (j l : ℕ → ℕ) (n i : ℕ)
    (m : Measurable F) : Measurable (both U W j l n i F) :=
  ((d.value_m U j l n i).comp measurable_snd).mul
    (m.comp (measurable_id.prodMap (collect_m j l n i)))

omit [MetricSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem Admissible.inspect_m (d : Admissible W) (U : A → K) (j l : ℕ → ℕ) (n i : ℕ)
    (m : Measurable F) : Measurable (inspect U W j l n i F) :=
  ((d.measurable _).comp (R_m U _)).mul
    ((d.both_m U j l n (i+1) m).comp (Bridge.ends_m _))

theorem peel [IsProbabilityMeasure ν] (h : TwoEnds p U a ν ρ e) (d : Admissible W)
    (tail : Compared p U a ν ρ W j l n (i+1))
    (m : Measurable F) (b : ∀ z, F z ∈ Icc 0 1) :
    |(∫ x, inspect U W j l n i F x ∂p.μ) -
      factor U a ν W j (n+1) i * ∫ z, F z ∂p.pair.fst.prod (product p l n (i+1))| ≤
      error p U a ν ρ W j (n+1) i := by
  have mb := d.both_m U j l n (i+1) m
  have bb (z : Bridge.Ends A) : both U W j l n (i+1) F z ∈ Icc 0 1 :=
    unit_product (d.value_unit U j l n (i+1) z.2) (b _)
  rw [factor_next,error_next]
  refine triangle (h.single (j i) (d.measurable i) (d.unit i) mb bb) ?_
    (unit_average (d.unit i))
  refine section_bound (Bridge.unit_int mb (fun z => unit_abs (bb z)))
    (Bridge.unit_int m (fun z => unit_abs (b z))) ?_
  intro x
  exact tail (fun y => F (x,y)) (m.comp measurable_prodMk_left) (fun _ => b _)

end Gaps

end CutOverlaps.History.Junction.Rotor
end
