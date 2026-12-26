import CutOverlaps.JunctionGraphs
import CutOverlaps.PassageResampling
import CutOverlaps.PassageSpeed
import Mathlib.Probability.ConditionalExpectation

/-! Draw a comparison row conditional on the original prefix. The
suffix is read literally from the same original path. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)}
    {u t ε δ : ℝ}

def output (s : A → RatioMark K) (n m : ℕ) (z : Path A × (Word A n × Turn K)) :
    Path A × Turn K :=
  (replaceWord 0 z.2.1 z.1,z.2.2 * turn s (block n m z.1))

theorem output_m (s : A → RatioMark K) (n m : ℕ) :
    Measurable (output s n m) :=
  (patch_m.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((measurable_snd.comp measurable_snd).mul
      (((measurable_of_countable (turn s)).comp (measurable_block _ _)).comp measurable_fst))

namespace Plan
variable (L : Plan p μ n δ ε)

def rowsKernel : ProbabilityTheory.Kernel (Path A) (Word A n × Turn K) :=
  ⟨fun x => L.q (block 0 n x),(measurable_of_countable L.q).comp (measurable_block _ _)⟩

omit [BorelSpace (Turn K)] in
instance rows_markov : IsMarkovKernel L.rowsKernel :=
  ⟨fun _ => (L.rows _).prob⟩

def realize (m : ℕ) := (p.μ ⊗ₘ L.rowsKernel).map (output s n m)

instance prob (m : ℕ) : IsProbabilityMeasure (L.realize m) :=
  Measure.isProbabilityMeasure_map (output_m _ _ _).aemeasurable

theorem mean (m : ℕ) {F : Path A × Turn K → ℝ} (mf : Measurable F) (hf : UnitTest F) :
    (∫ z, F z ∂L.realize m) = ∫ x, ∫ y, F (output s n m (x,y)) ∂L.q (block 0 n x) ∂p.μ := by
  rw [realize,integral_map (output_m _ _ _).aemeasurable mf.aestronglyMeasurable]
  exact Measure.integral_compProd (bounded (mf.comp (output_m _ _ _)) (fun _ => hf _) _)

theorem exterior (m : ℕ) :
    (L.realize m).map (Bridge.exterior (n+m) ∘ Prod.fst) =
      p.μ.map (Bridge.exterior (n+m)) := by
  have eq : (Bridge.exterior (n+m) ∘ Prod.fst) ∘ output s n m =
      Bridge.exterior (n+m) ∘ Prod.fst := by
    funext z
    exact tail_fixed _ _ _
  rw [realize,Measure.map_map ((Bridge.exterior_m _).comp measurable_fst) (output_m _ _ _),
    eq,←Measure.map_map (Bridge.exterior_m _) measurable_fst]
  exact congrArg (Measure.map (Bridge.exterior (n+m))) (Measure.fst_compProd _ _)

theorem total (m : ℕ) {T : Set (Path A)} (mt : MeasurableSet T) :
    |((L.realize m).map Prod.fst).real T - p.μ.real T| ≤ ε := by
  have mf : Measurable (fun z : Path A × Turn K => Bridge.bit T z.1) :=
    (Bridge.bit_m mt).comp measurable_fst
  rw [map_measureReal_apply measurable_fst mt,←integral_indicator_one (measurable_fst mt)]
  change |(∫ z, Bridge.bit T z.1 ∂L.realize m) - p.μ.real T| ≤ _
  rw [L.mean m mf (fun _ => Bridge.bit_range _ _)]
  have e (x : Path A) :
      (∫ z, Bridge.bit T (output s n m (x,z)).1 ∂L.q (block 0 n x)) =
      chance T (fun w => (L.q w).map Prod.fst) x := by
    rw [chance,integral_map measurable_fst.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  simp only [e]
  exact L.cost T mt

end Plan

end CutOverlaps.History.Junction.Whirl
end

/-! A common geometric progression works for all final error levels.
Only the starting length and the terminal number of slots depend on
the error level. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

variable {v : ℝ} {R η : ℕ → ℝ}
local notation "OrbitPlan" => Dictionary.MetricCode.Whirl.Schedule

omit [IsProbabilityMeasure μ] [BorelSpace (Turn K)] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] in
theorem terminal (z : OrbitPlan μ v R η) (pe : 0 < ε) (cap : ε ≤ 1/4) :
    ∃ l : ℕ, ∀ᶠ j : ℕ in atTop, Accuracy μ (R j) (R (j+1)) ε l := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤3/4) (by norm_num)
  obtain ⟨l,hl⟩ := (h.eventually_lt_const (by positivity : 0 < ε^2/8)).exists
  refine ⟨l,?_⟩
  filter_upwards [z.clears.eventually_lt_const (by positivity : 0 < ε^2/32)] with j small
  exact ⟨z.pos _,pe,cap,η j,z.improve j,by linarith only [hl,small]⟩

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]
    [PreconnectedSpace (CompactTurn.kernel s)] [Nonempty A]

theorem progression (z : OrbitPlan μ v R η)
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1/4 →
      ∃ L b : ℕ, ∀ᶠ j : ℕ in atTop,
        Nonempty (Plan p μ (L*(k^(j+1)*b)) (2*R (j+2)) (16*ε)) := by
  have gain (j : ℕ) : Pool.Good μ (R j) (R (j+1)) := by
    obtain ⟨B,h,_⟩ := z.improve j
    exact ⟨B,h⟩
  obtain ⟨k,pk,all⟩ := scales p tr pos (P := fun j => both μ (R j))
    (seed tr pos (z.pos 0)) (fun j => advance (gain j))
  refine ⟨k,pk,fun ε pe cap => ?_⟩
  obtain ⟨l,accurate⟩ := terminal z pe cap
  obtain ⟨m,pm,cost⟩ :=
    penalty (by norm_num : (0:ℝ)<1/16) (by norm_num) (l+4) pe
  obtain ⟨L,pl,ready⟩ :=
    shortage tr pos (by norm_num : (0:ℝ)<1/16) (by norm_num) pm pe
  cases L with
  | zero => omega
  | succ L =>
    obtain ⟨d,hd⟩ := eventually_atTop.mp ready
    obtain ⟨r,⟨b,pb,width,rich⟩,close,⟨seam⟩,hr⟩ :=
      (all.and ((uniform_redraw p L pe).and
        ((Bridge.seams p (by positivity : 0 < ε^2/4)).and (eventually_ge_atTop d)))).exists
    refine ⟨L+1,b,?_⟩
    filter_upwards [(tendsto_add_atTop_nat 1).eventually accurate] with j good
    have kpos : 0 < k := by omega
    have h : r ≤ k^(j+1)*b :=
      (show r ≤ b by omega).trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact plan h (Nat.succ_pos L) good seam (close _ h) (hd _ (hr.trans h)) cost (rich j)

end CutOverlaps.History.Junction.Whirl
end

/-! Appending a fixed suffix transports the label and the target
coset. The conditional test may read the entire exterior. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem turn_append (s : A → RatioMark K) (v : Word A n) (w : Word A m) :
    turn s (Fin.append v w) = turn s v * turn s w := by
  rw [turn,List.ofFn_fin_append,Shuffle.append]
  rfl

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem label_append {a b : Word A n} (h : label s a = label s b) (w : Word A m) :
    label s (Fin.append a w) = label s (Fin.append b w) := by
  obtain ⟨perm,mem⟩ := (label_iff _ _).1 h
  rw [label_iff,List.ofFn_fin_append,List.ofFn_fin_append,turn_append,turn_append]
  have hw : turn s w ∈ hull s := Shuffle.rotation_mem _ _
  have e := Shuffle.conjugate ((hull s).inv_mem hw) mem
  refine ⟨perm.append_right _,?_⟩
  simp only [inv_inv,mul_inv_rev,mul_assoc] at e ⊢
  exact e

def exteriorAverage (μ : Measure (CompactTurn.kernel s)) (n : ℕ)
    (F : Path A × Turn K → ℝ) (x : Path A) :=
  ∫ y, F (x,y.val * turn s (block 0 n x)) ∂μ

omit [BorelSpace (Turn K)] in
theorem rot_m (s : A → RatioMark K) (n : ℕ) :
    Measurable (fun x => turn s (block 0 n x)) :=
  (measurable_of_countable (turn s)).comp (measurable_block _ _)

theorem exteriorAverage_m (μ : Measure (CompactTurn.kernel s)) [IsProbabilityMeasure μ]
    (n : ℕ) {F : Path A × Turn K → ℝ} (m : Measurable F) :
    Measurable (exteriorAverage μ n F) := by
  have a : Measurable fun z : Path A × CompactTurn.kernel s =>
      F (z.1,z.2.val * turn s (block 0 n z.1)) :=
    m.comp (measurable_fst.prodMk ((measurable_subtype_coe.comp measurable_snd).mul
      ((rot_m s n).comp measurable_fst)))
  exact a.stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSingletonClass A] [Countable A] in
theorem exteriorAverage_unit (n : ℕ) {F : Path A × Turn K → ℝ} (m : Measurable F)
    (b : UnitTest F) : UnitTest (exteriorAverage μ n F) := fun _ =>
  bounded_mean (m.comp (measurable_const.prodMk
    (measurable_subtype_coe.mul measurable_const))) (fun _ => b _) μ

def Reads (s : A → RatioMark K) (n : ℕ) (F : Path A × Turn K → ℝ) :=
  ∀ x y, Bridge.exterior n x = Bridge.exterior n y →
    label s (block 0 n x) = label s (block 0 n y) → ∀ g, F (x,g) = F (y,g)

def Uniform (μ : Measure (CompactTurn.kernel s)) (n : ℕ) (ρ : Measure (Path A × Turn K)) :=
  ∀ F : Path A × Turn K → ℝ, Measurable F → UnitTest F → Reads s n F →
    (∫ z, F z ∂ρ) = ∫ z, exteriorAverage μ n F z.1 ∂ρ

namespace Plan
variable (L : Plan p μ n δ ε)

theorem uniform (m : ℕ) : Uniform μ (n+m) (L.realize m) := by
  intro F mf b far
  have ma : Measurable (fun z : Path A × Turn K => exteriorAverage μ (n+m) F z.1) :=
    (exteriorAverage_m μ _ mf).comp measurable_fst
  rw [L.mean m mf b,L.mean m ma (fun z => exteriorAverage_unit _ mf b z.1)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  let G := fun y : Word A n × Turn K => F (output s n m (x,y))
  have mg : Measurable G := mf.comp ((output_m _ _ _).comp measurable_prodMk_left)
  have flat (u v : Word A n) (h : label s u = label s v) (g) :
      G (u,g) = G (v,g) := by
    apply far (replaceWord 0 u x) (replaceWord 0 v x)
    · rw [tail_fixed,tail_fixed]
    rw [read_patch, read_patch]
    exact label_append h _
  refine ((L.rows (block 0 n x)).haar G mg (fun _ => b _) flat).trans ?_
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  unfold average exteriorAverage
  apply integral_congr_ae
  apply Eventually.of_forall
  intro g
  simp only [G,output,read_patch,turn_append,mul_assoc]

end Plan

end CutOverlaps.History.Junction.Whirl
end

/-! The quantitative rotation group input on the actual derived
subgroup gives a comparison on a prefix of every long word. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

variable [CompactSpace (CompactTurn.kernel s)]
    [PreconnectedSpace (CompactTurn.kernel s)] [Nonempty A]

theorem prefixes (μ : Measure (CompactTurn.kernel s)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p) :
    ∃ β : ℝ, 0 < β ∧ ∀ (ε C : ℝ), 0 < ε → ε ≤ 1/4 → 0 ≤ C →
      ∀ᶠ m : ℕ in atTop, ∃ (n : ℕ) (d : ℝ), n ≤ m ∧
        C*d ≤ Real.exp (-((m:ℝ)^β)) ∧ Nonempty (Plan p μ n d (16*ε)) := by
  obtain ⟨v,R,η,z⟩ := Dictionary.MetricCode.Whirl.schedule
    (Cone.ratios (CompactTurn.kernel s) μ) (Covar.polynomial_speeds (hull s))
  obtain ⟨k,pk,all⟩ := progression z tr pos
  obtain ⟨β,pb,long⟩ := Dictionary.MetricCode.Whirl.exponent z.rate (k := k) (by omega)
  refine ⟨β,pb,fun ε C pe cap nn => ?_⟩
  obtain ⟨L,b,good⟩ := all ε pe cap
  obtain ⟨J,hj⟩ := eventually_atTop.mp good
  filter_upwards [long (L*b) J (C*2)] with m hm
  obtain ⟨j,big,fit,near⟩ := hm
  refine ⟨L*(k^(j+1)*b),2*R (j+2),?_,?_,hj j big⟩
  · rwa [Nat.mul_left_comm]
  rw [←mul_assoc]
  exact near _ (z.small _) (by positivity)

end CutOverlaps.History.Junction.Whirl
end

/-! The law of (observation,rotation) equals the law obtained by
independently right-multiplying the word rotation by normalized Haar.
The observation may contain the entire exterior. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

variable {Y : Type*} [MeasurableSpace Y] {a : Turn K → Turn K}
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]

def HaarGiven (μ : Measure (CompactTurn.kernel s)) (n : ℕ)
    (ρ : Measure (Path A × Turn K)) (a : Turn K → Turn K) (B : Path A → Y) :=
  ρ.map (fun z => (B z.1,a z.2)) =
    (ρ.prod μ).map (fun z => (B z.1.1,a (turn s (block 0 n z.1.1))*z.2.val))

theorem Uniform.conditional (h : Uniform μ n ρ)
    (ma : Measurable a) (tr : Transfers μ a) {B : Path A → Y} (mb : Measurable B)
    (depends : ∀ x y, Bridge.exterior n x = Bridge.exterior n y →
      label s (block 0 n x) = label s (block 0 n y) → B x = B y) :
    HaarGiven μ n ρ a B := by
  let f : Path A × Turn K → Y × Turn K := fun z => (B z.1,a z.2)
  let g : (Path A × Turn K) × CompactTurn.kernel s → Y × Turn K :=
    fun z => (B z.1.1,a (turn s (block 0 n z.1.1))*z.2.val)
  have mf : Measurable f := (mb.comp measurable_fst).prodMk (ma.comp measurable_snd)
  have mg : Measurable g := (mb.comp (measurable_fst.comp measurable_fst)).prodMk
    ((ma.comp ((rot_m s n).comp (measurable_fst.comp measurable_fst))).mul
      (measurable_subtype_coe.comp measurable_snd))
  haveI := Measure.isProbabilityMeasure_map (μ := ρ) mf.aemeasurable
  haveI := Measure.isProbabilityMeasure_map (μ := ρ.prod μ) mg.aemeasurable
  change ρ.map f = (ρ.prod μ).map g
  apply Measure.ext
  intro T mt
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      ←measureReal_def,←measureReal_def,←integral_indicator_one mt,←integral_indicator_one mt]
  have mbt : Measurable (Bridge.bit T) := Bridge.bit_m mt
  change (∫ z, Bridge.bit T z ∂ρ.map f) = ∫ z, Bridge.bit T z ∂(ρ.prod μ).map g
  rw [integral_map mf.aemeasurable mbt.aestronglyMeasurable,
    integral_map mg.aemeasurable mbt.aestronglyMeasurable]
  let F := fun z => Bridge.bit T (f z)
  have read : Reads s n F := by
    intro x y he hl t
    simp only [F,f,depends x y he hl]
  have e := h F (mbt.comp mf) (fun _ => Bridge.bit_range _ _) read
  refine e.trans ?_
  rw [integral_prod _ (bounded (F := fun z => Bridge.bit T (g z)) (mbt.comp mg)
    (fun _ => Bridge.bit_range _ _) _)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  exact tr _ (Shuffle.rotation_mem s (List.ofFn (block 0 n z.1)))
    (fun t => Bridge.bit T (B z.1,t)) (mbt.comp measurable_prodMk_left)
    (fun _ => Bridge.bit_range _ _)

end CutOverlaps.History.Junction.Whirl
end

/-! A pointwise bound on the sampled prefix survives right
multiplication by the literal suffix. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)}
    {u t ε δ : ℝ}

namespace Plan
variable (L : Plan p μ n δ ε)

theorem ae_output (m : ℕ) (P : Path A × Turn K → Prop)
    (h : MeasurableSet {z | P z})
    (e : ∀ x, ∀ᵐ y ∂L.q (block 0 n x), P (output s n m (x,y))) :
    ∀ᵐ z ∂L.realize m, P z := by
  have a : ∀ᵐ x ∂p.μ, ∀ᵐ y ∂L.rowsKernel x, P (output s n m (x,y)) :=
    Eventually.of_forall e
  have b : ∀ᵐ z ∂p.μ ⊗ₘ L.rowsKernel, P (output s n m z) :=
    Measure.ae_compProd_of_ae_ae (p := fun z => P (output s n m z))
      (h.preimage (output_m s n m)) a
  exact (ae_map_iff (output_m s n m).aemeasurable h).mpr b

theorem near (m : ℕ) :
    ∀ᵐ z ∂L.realize m, dist (turn s (block 0 (n+m) z.1)) z.2 ≤ δ := by
  have meas : MeasurableSet {z : Path A × Turn K |
      dist (turn s (block 0 (n+m) z.1)) z.2 ≤ δ} :=
    measurableSet_le (((rot_m s (n+m)).comp measurable_fst).dist measurable_snd) measurable_const
  refine L.ae_output m _ meas (fun x => ?_)
  refine (L.rows (block 0 n x)).near.mono (fun y hy => ?_)
  simp only [output,read_patch,turn_append]
  exact (Rotor.right (turn s (block n m x)) (turn s y.1) y.2).le.trans hy

end Plan

end CutOverlaps.History.Junction.Whirl
end

/-! Frobenius error is a measurable random variable. The almost
sure bound implies the same bound on its actual conditional
expectation with respect to any measurable observation. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}
variable {Y : Type*} [MeasurableSpace Y] {a : Turn K → Turn K}
    {ρ : Measure (Path A × Turn K)} [IsProbabilityMeasure ρ]

open CutOverlaps.Dictionary.MetricCode.Whirl

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] in
theorem frobenius_c :
    Continuous (fun z : Turn K × Turn K => Dictionary.MetricCode.Whirl.frobenius z.1 z.2) := by
  have iso : Isometry (Rotor.matrix (K := K)) := isometry_iff_dist_eq.mpr fun _ _ => rfl
  have d : Continuous (fun z : Turn K × Turn K => Rotor.matrix z.1 - Rotor.matrix z.2) :=
    (iso.continuous.comp continuous_fst).sub (iso.continuous.comp continuous_snd)
  unfold Dictionary.MetricCode.Whirl.frobenius Speed.energy
  exact (continuous_finset_sum _ fun _ _ =>
    ((d.clm_apply continuous_const).norm.pow 2)).sqrt

def error (s : A → RatioMark K) (n : ℕ) (a : Turn K → Turn K) (z : Path A × Turn K) :=
  Dictionary.MetricCode.Whirl.frobenius (a (turn s (block 0 n z.1))) (a z.2)

theorem error_m (s : A → RatioMark K) (n : ℕ) (ma : Measurable a) :
    Measurable (error s n a) := by
  let f := fun z : Path A × Turn K => (a (turn s (block 0 n z.1)),a z.2)
  have m : Measurable f := ((ma.comp ((rot_m s n).comp measurable_fst)).prodMk
    (ma.comp measurable_snd))
  let g := fun z : Turn K × Turn K => Dictionary.MetricCode.Whirl.frobenius z.1 z.2
  have h : Measurable g := (frobenius_c (K := K)).measurable
  have e : error s n a = g ∘ f := rfl
  rw [e]
  exact h.comp m

abbrev information (B : Path A → Y) : MeasurableSpace (Path A × Turn K) :=
  MeasurableSpace.comap (B ∘ Prod.fst) inferInstance

structure Comparison (μ : Measure (CompactTurn.kernel s)) (n : ℕ) (δ : ℝ)
    (ρ : Measure (Path A × Turn K)) (a : Turn K → Turn K) (B : Path A → Y) : Prop where
  exactLaw : HaarGiven μ n ρ a B
  pointwise : ∀ᵐ z ∂ρ, error s n a z ≤ δ
  conditional : ρ[error s n a | information B] ≤ᵐ[ρ] fun _ => δ

theorem Uniform.compare (h : Uniform μ n ρ)
    (ma : Measurable a) (tr : Transfers μ a) {B : Path A → Y} (mb : Measurable B)
    (depends : ∀ x y, Bridge.exterior n x = Bridge.exterior n y →
      label s (block 0 n x) = label s (block 0 n y) → B x = B y)
    (bound : ∀ᵐ z ∂ρ, error s n a z ≤ δ) :
    Comparison μ n δ ρ a B := by
  refine ⟨h.conditional ma tr mb depends,bound,?_⟩
  have le : information (K := K) B ≤ (inferInstance : MeasurableSpace (Path A × Turn K)) :=
    (mb.comp measurable_fst).comap_le
  have it : Integrable (error s n a) ρ :=
    (integrable_const δ).mono' (error_m s n ma).aestronglyMeasurable
      (bound.mono fun z hz => by
        rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ error s n a z from Real.sqrt_nonneg _)]
        exact hz)
  have e := condExp_mono (m := information B) it (integrable_const δ) bound
  rw [condExp_const le] at e
  exact e

end CutOverlaps.History.Junction.Whirl
end

/-! The same joint law works for the direct and inverse rotations,
and both with and without the entire exterior in the observation. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}
open scoped Layer.Plant
open CutOverlaps.Dictionary.MetricCode.Whirl

def key (s : A → RatioMark K) (n : ℕ) (x : Path A) :=
  label s (block 0 n x)

def full (s : A → RatioMark K) (n : ℕ) (x : Path A) :=
  (Bridge.exterior n x,key s n x)

structure Certificate (μ : Measure (CompactTurn.kernel s)) (n : ℕ) (d : ℝ)
    (ρ : Measure (Path A × Turn K)) : Prop where
  direct : Comparison μ n d ρ id (key s n)
  inverse : Comparison μ n d ρ Inv.inv (key s n)
  exterior : Comparison μ n d ρ id (full s n)
  exterior_inverse : Comparison μ n d ρ Inv.inv (full s n)

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]
namespace Plan
variable (L : Plan p μ n δ ε)

theorem certificate (m : ℕ) {d : ℝ}
    (fit : Real.sqrt (Fintype.card K) * δ ≤ d) :
    Certificate μ (n+m) d (L.realize m) := by
  have f := L.uniform m
  have mk : Measurable (key s (n+m)) :=
    (measurable_of_countable (label s)).comp (measurable_block _ _)
  have mr : Measurable (full s (n+m)) := (Bridge.exterior_m _).prodMk mk
  have direct : ∀ᵐ z ∂L.realize m, error s (n+m) id z ≤ d :=
    (L.near m).mono fun _ hz =>
      (Dictionary.MetricCode.Whirl.cost _ _).trans
        ((mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)).trans fit)
  have inverse : ∀ᵐ z ∂L.realize m, error s (n+m) Inv.inv z ≤ d :=
    (L.near m).mono fun _ hz =>
      (inverse_cost _ _).trans ((mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)).trans fit)
  exact ⟨f.compare measurable_id forward mk (fun _ _ _ h => h) direct,
    f.compare measurable_inv backward mk (fun _ _ _ h => h) inverse,
    f.compare measurable_id forward mr (fun _ _ he h => Prod.ext he h) direct,
    f.compare measurable_inv backward mr (fun _ _ he h => Prod.ext he h) inverse⟩

end Plan

end CutOverlaps.History.Junction.Whirl
end

/-! Rotation comparison for a stationary law with forbidden words.
The same two-sided realization has unchanged exterior at each length,
stretched-exponential conditional precision at all sufficiently large
lengths, and total-variation cost tending to zero. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

def StableLaw (p : Law A) (K : Type*) [Fintype K] [MeasurableSpace (Turn K)] (n : ℕ) :=
  {ρ : Measure (Path A × Turn K) // IsProbabilityMeasure ρ ∧
    ρ.map (Bridge.exterior n ∘ Prod.fst) = p.μ.map (Bridge.exterior n)}

def Price (p : Law A) (ρ : Measure (Path A × Turn K)) (ε : ℝ) :=
  ∀ T : Set (Path A), MeasurableSet T → |(ρ.map Prod.fst).real T - p.μ.real T| ≤ ε

def words (ρ : Measure (Path A × Turn K)) (n : ℕ) :=
  (ρ.map Prod.fst).map (block 0 n)

structure Rotation (p : Law A) (μ : Measure (CompactTurn.kernel s)) (β : ℝ)
    (ρ : ℕ → Measure (Path A × Turn K)) : Prop where
  positive : 0 < β
  prob : ∀ n, IsProbabilityMeasure (ρ n)
  marginal : ∀ n, IsProbabilityMeasure (words (ρ n) n)
  outside : ∀ n, (ρ n).map (Bridge.exterior n ∘ Prod.fst) = p.μ.map (Bridge.exterior n)
  paths : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Price p (ρ n) ε
  blocks : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Close (source p n) (words (ρ n) n) ε
  comparison : ∀ᶠ n : ℕ in atTop, Certificate μ n (Real.exp (-((n:ℝ)^β))) (ρ n)

omit [Countable A] [MeasurableSingletonClass A] in
theorem base (p : Law A) (K : Type*) [Fintype K] [MeasurableSpace (Turn K)] (n : ℕ) :
    Nonempty (StableLaw p K n) := by
  let f : Path A → Path A × Turn K := fun x => (x,1)
  have mf : Measurable f := measurable_id.prodMk measurable_const
  refine ⟨p.μ.map f,Measure.isProbabilityMeasure_map mf.aemeasurable,?_⟩
  exact Measure.map_map ((Bridge.exterior_m n).comp measurable_fst) mf

omit [BorelSpace (Turn K)] in
theorem Price.word {ρ : Measure (Path A × Turn K)} (h : Price p ρ ε) (n : ℕ) :
    Close (source p n) (words ρ n) ε := by
  intro T
  have m := Layer.measurable T
  rw [source,words,map_measureReal_apply (measurable_block _ _) m,
    map_measureReal_apply (measurable_block _ _) m]
  exact h _ (measurable_block _ _ m)

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]
    [PreconnectedSpace (CompactTurn.kernel s)] [Nonempty A]

theorem rotate_with (μ : Measure (CompactTurn.kernel s)) [IsProbabilityMeasure μ]
    [μ.IsHaarMeasure] (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p) :
    ∃ (β : ℝ) (ρ : ℕ → Measure (Path A × Turn K)), Rotation p μ β ρ := by
  obtain ⟨β,pb,h⟩ := prefixes μ tr pos
  let P := fun n (x : StableLaw p K n) ε =>
    Price p x.val ε ∧ Certificate μ n (Real.exp (-((n:ℝ)^β))) x.val
  have mono (n) (x : StableLaw p K n) (a b : ℝ) (le : a ≤ b) (ok : P n x a) : P n x b :=
    ⟨fun _ m => (ok.1 _ m).trans le,ok.2⟩
  have ready (ε : ℝ) (pe : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∃ x, P n x ε := by
    let η := min (ε/16) (1/4)
    have py : 0 < η := by unfold η; positivity
    have up : 16*η ≤ ε := by
      linarith only [show η ≤ ε/16 from min_le_left _ _]
    filter_upwards [h η (Real.sqrt (Fintype.card K)) py (min_le_right _ _) (Real.sqrt_nonneg _)]
      with m hm
    obtain ⟨n,d,le,fit,⟨L⟩⟩ := hm
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
    exact ⟨⟨L.realize r,L.prob r,L.exterior r⟩,fun _ mt => (L.total r mt).trans up,
      L.certificate r fit⟩
  obtain ⟨f,win⟩ := diagonal (fun n => Classical.choice (base p K n)) P mono ready
  refine ⟨β,fun n => (f n).val,pb,fun n => (f n).property.1,?_,
    fun n => (f n).property.2,fun ε pe => (win ε pe).mono (fun _ h => h.1),?_,
    (win 1 zero_lt_one).mono (fun _ h => h.2)⟩
  · intro n
    haveI := (f n).property.1
    haveI := Measure.isProbabilityMeasure_map (μ := (f n).val) measurable_fst.aemeasurable
    exact Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable
  intro ε pe
  exact (win ε pe).mono (fun n h => h.1.word n)

end CutOverlaps.History.Junction.Whirl
end

/-! Rotation comparison in the original orthogonal alphabet.
Work on the support of the single-letter law, with no condition
on the support of longer words. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {A K : Type*} [Fintype K] {n : ℕ}

def markers (g : A → Turn K) (i : A) : RatioMark K where
  act := (g i).toLinearEquiv.toAddEquiv.toAddMonoidHom
  ratio := 1
  pos := zero_lt_one
  small := le_rfl
  metric x y := ((g i).isometry.dist_eq x y).trans (one_mul _).symm

theorem letter (g : A → Turn K) (i : A) : (markers g i).unitaryPart = g i := by
  apply DFunLike.ext
  intro x
  have e := (markers g i).act_unitary x
  change g i x = (1:ℝ) • _ at e
  rw [one_smul] at e
  exact e.symm

theorem product (g : A → Turn K) (w : Word A n) :
    turn (markers g) w = ((List.ofFn w).map g).prod := by
  simp only [turn, Shuffle.rotation, letter]

theorem closed (g : A → Turn K) :
    hull (markers g) = (Subgroup.closure (Set.range g)).topologicalClosure := by
  simp only [hull, Nearby.generated, letter]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] {p : Law A}

theorem rotate (s : A → RatioMark K)
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p) :
    ∃ (μ : Measure (CompactTurn.kernel s)) (β : ℝ) (ρ : ℕ → Measure (Path A × Turn K)),
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧ Rotation p μ β ρ := by
  haveI : Nonempty A := by
    obtain ⟨x,_⟩ := (show ∀ᵐ _ ∂p.μ, True from Eventually.of_forall (fun _ => trivial)).exists
    exact ⟨x 0⟩
  letI : CompactSpace (CompactTurn.kernel s) :=
    isCompact_iff_compactSpace.mp (derived_closed (hull s)).isCompact
  letI : PreconnectedSpace (CompactTurn.kernel s) :=
    isPreconnected_iff_preconnectedSpace.mp (kernel_connected s)
  let ν := Cone.haar (CompactTurn.kernel s)
  obtain ⟨β,ρ,h⟩ := rotate_with ν tr pos
  exact ⟨ν,β,ρ,inferInstance,inferInstance,h⟩

theorem rotations (g : A → Turn K)
    (tr : CommonStates.Readout.Trivial p.pair) (pos : Bridge.AllLetters p) :
    ∃ (μ : Measure (CompactTurn.kernel (markers g))) (β : ℝ) (ρ : ℕ → Measure (Path A × Turn K)),
      IsProbabilityMeasure μ ∧ μ.IsHaarMeasure ∧ Rotation p μ β ρ :=
  rotate (markers g) tr pos

end CutOverlaps.History.Junction.Whirl
end
