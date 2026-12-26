import CutOverlaps.PassageDuality

/-! The set of attainable word marginals is convex. Conditioning
on a label need not use a single common rotation representative. -/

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

open Layer

theorem mixtures : Mixtures (choices μ δ n) := by
  rintro _ ⟨ρ,h,rfl⟩ _ ⟨σ,g,rfl⟩ a b ha hb one
  haveI := h.prob
  haveI := g.prob
  let τ := ENNReal.ofReal a • ρ + ENNReal.ofReal b • σ
  haveI pt : IsProbabilityMeasure τ := by
    constructor
    simp only [τ,Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
      ←ENNReal.ofReal_add ha hb,one,ENNReal.ofReal_one]
  have mix {F : Word A n × Turn K → ℝ} (mf : Measurable F) (hf : UnitTest F) :
      (∫ z, F z ∂τ) = a*(∫ z, F z ∂ρ) + b*(∫ z, F z ∂σ) := by
    unfold τ
    rw [integral_add_measure ((bounded mf hf _).smul_measure ENNReal.ofReal_ne_top)
      ((bounded mf hf _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,
      integral_smul_measure,ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,
      smul_eq_mul,smul_eq_mul]
  refine ⟨τ.map Prod.fst,⟨τ,⟨pt,ae_add_measure_iff.mpr ⟨Measure.ae_smul_measure h.near _,
    Measure.ae_smul_measure g.near _⟩,?_⟩,rfl⟩,?_⟩
  · intro F mf hf flat
    rw [mix mf hf,h.haar F mf hf flat,g.haar F mf hf flat]
    exact (mix ((measurable_of_countable (average μ F)).comp measurable_fst)
      (fun z => average_unit mf hf z.1)).symm
  intro T
  have e (q : Measure (Word A n × Turn K)) :
      (q.map Prod.fst).real T = ∫ z, test T z.1 ∂q := by
    rw [←test_mean,integral_map measurable_fst.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rw [e,e,e]
  exact mix ((measurable_of_countable _).comp measurable_fst) (fun z => unit_test T z.1)

end CutOverlaps.History.Junction.Whirl
end

/-! Haar on a left translate agrees with Haar on the corresponding
right translate. Inversion is treated simultaneously. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer

theorem reverse_haar {Γ : Type*} [Group Γ] [MeasurableSpace Γ] [MeasurableMul₂ Γ]
    [MeasurableInv Γ] (q : Measure Γ) [IsProbabilityMeasure q] [q.IsMulLeftInvariant]
    {f : Γ → ℝ} (m : Measurable f) (b : UnitTest f) :
    (∫ z, f z⁻¹ ∂q) = ∫ z, f z ∂q := by
  have mf : Measurable (Function.uncurry (fun x y : Γ => f (y⁻¹*x))) :=
    m.comp (measurable_snd.inv.mul measurable_fst)
  have e := integral_integral_swap (bounded mf (fun _ => b _) (q.prod q))
  have left (x : Γ) : (∫ y, f (y⁻¹*x) ∂q) = ∫ z, f z⁻¹ ∂q := by
    simpa only [mul_inv_rev,inv_inv] using
      (integral_mul_left_eq_self (μ := q) (fun z => f z⁻¹) x⁻¹)
  simpa only [left,integral_mul_left_eq_self,integral_const,probReal_univ,one_smul] using e

variable {A : Type*}
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}

def Transfers (μ : Measure (CompactTurn.kernel s)) (a : Turn K → Turn K) :=
  ∀ U ∈ hull s, ∀ f : Turn K → ℝ, Measurable f → UnitTest f →
    (∫ z, f (a (z.val * U)) ∂μ) = ∫ z, f (a U * z.val) ∂μ

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]

omit [IsProbabilityMeasure μ] in
theorem forward : Transfers μ id := by
  intro U hu f mf _
  have c : MeasurePreserving (twist hu) μ μ :=
    MonoidHom.measurePreserving (twist_iso hu).continuous (twist_onto hu) rfl
  let g := fun z : CompactTurn.kernel s => f (z.val*U)
  have mg : Measurable g := mf.comp (measurable_subtype_coe.mul measurable_const)
  have e := integral_map (μ := μ) c.measurable.aemeasurable mg.aestronglyMeasurable
  rw [c.map_eq] at e
  refine e.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  change f (U*z.val*U⁻¹*U) = f (U*z.val)
  rw [inv_mul_cancel_right]

omit [CompactSpace (CompactTurn.kernel s)] in
theorem backward : Transfers μ Inv.inv := by
  intro U _ f mf b
  let g := fun z : CompactTurn.kernel s => f (U⁻¹*z.val)
  have mg : Measurable g := mf.comp (measurable_const.mul measurable_subtype_coe)
  simp only [mul_inv_rev]
  exact reverse_haar μ mg (fun _ => b _)

end CutOverlaps.History.Junction.Whirl
end

/-! The gain exponent is independent of the initial length and the
number of terminal slots. A bounded loss in geometric depth fills
all sufficiently large lengths by a prefix followed by a fixed tail. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells Orbit Rotor CompactTurn InnerProductSpace Regular Offer Cone Sieve
namespace Whirl

theorem lengths {k : ℕ} (hk : 1 < k) (b J : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ j : ℕ, J ≤ j ∧ k^(j+1)*b ≤ m ∧ m ≤ k^(2*j) := by
  filter_upwards [eventually_ge_atTop (k^(2*b+J+4)), eventually_gt_atTop 0] with m h pm
  have high := (Nat.le_log_iff_pow_le hk pm.ne').2 h
  let j := Nat.log k m - b - 1
  have pk : 0 < k := by omega
  refine ⟨j,by unfold j; omega,?_,?_⟩
  · calc
      _ ≤ k^(j+1)*k^b := Nat.mul_le_mul_left _ (Nat.lt_pow_self hk).le
      _ = k^(Nat.log k m) := by rw [←pow_add,show j+1+b=Nat.log k m by unfold j; omega]
      _ ≤ _ := Nat.pow_log_le_self k pm.ne'
  exact (Nat.lt_pow_succ_log_self hk m).le.trans
    (Nat.pow_le_pow_right pk (by unfold j; omega))

theorem exponent {u : ℝ} {k : ℕ} (hu : 1 < u) (hk : 1 < k) :
    ∃ β : ℝ, 0 < β ∧ ∀ (b J : ℕ) (C : ℝ), ∀ᶠ m : ℕ in atTop, ∃ j : ℕ,
      J ≤ j ∧ k^(j+1)*b ≤ m ∧
      ∀ r : ℝ, r ≤ Real.exp (-(2*u^(j+2))) →
        0 ≤ C → C*r ≤ Real.exp (-((m:ℝ)^β)) := by
  obtain ⟨a,h⟩ := pow_unbounded_of_one_lt (k:ℝ) hu
  have pa : 0 < a := Nat.pos_of_ne_zero fun e => by
    rw [e,pow_zero] at h
    exact (show (1:ℝ) < k by exact_mod_cast hk).not_ge h.le
  let N := 2*a
  let β := 1/(N:ℝ)
  have pN : 0 < N := by unfold N; omega
  have pb : 0 < β := by unfold β; positivity
  have pu : 0 < u := by linarith
  refine ⟨β,pb,fun b J C => ?_⟩
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt C hu
  filter_upwards [lengths hk b (max d J)] with m good
  obtain ⟨j,hj,le,high⟩ := good
  refine ⟨j,(le_max_right _ _).trans hj,le,fun r lr nn => ?_⟩
  have vc : C ≤ Real.exp (u^j) := by
    have q := pow_le_pow_right₀ hu.le ((le_max_left _ _).trans hj)
    linarith only [hd,q,Real.add_one_le_exp (u^j)]
  have scale : (m:ℝ)^β ≤ u^j := by
    have e : (m:ℝ) ≤ (u^j)^N := by
      calc
        _ ≤ (k:ℝ)^(2*j) := by exact_mod_cast high
        _ ≤ (u^a)^(2*j) := pow_le_pow_left₀ (by positivity) h.le _
        _ = (u^j)^N := by rw [←pow_mul,←pow_mul,show a*(2*j)=j*N by unfold N; ring]
    refine (Real.rpow_le_rpow (by positivity) e pb.le).trans_eq ?_
    rw [←Real.rpow_natCast_mul (by positivity),show (N:ℝ)*β = 1 by
      unfold β; field_simp,Real.rpow_one]
  apply (mul_le_mul_of_nonneg_left lr nn).trans
  apply (mul_le_mul_of_nonneg_right vc (Real.exp_pos _).le).trans
  rw [←Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [scale,pow_le_pow_right₀ hu.le (Nat.le_add_right j 2)])

end Whirl
end CutOverlaps.Dictionary.MetricCode
end

/-! Lift a nearly stationary redraw to the whole path. Only the
outermost collar enters this estimate. No total-variation control
of a possibly unbounded density on exceptional words is needed. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open Layer Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
variable {ε : ℝ}

structure Redraw (p : Law A) (h : r ≤ n) (q : Word A n → Measure (Word A n)) (ε : ℝ) : Prop where
  retain : ∀ w, ∀ᵐ v ∂q w, edge h w = edge h v
  compare : ∀ F : Word A n → ℝ, UnitTest F →
    |(∫ x, F (block 0 n x) ∂p.μ) - ∫ x, ∫ v, F v ∂q (block 0 n x) ∂p.μ| ≤ ε

theorem path_it (p : Law A) {F : Word A n → ℝ} (b : UnitTest F) :
    Integrable (fun x => F (block 0 n x)) p.μ :=
  bounded ((measurable_of_countable F).comp (measurable_block _ _)) (fun _ => b _) _

theorem lift_redraw {h : r ≤ n} {q : Word A n → Measure (Word A n)}
    [∀ w, IsProbabilityMeasure (q w)] (close : Redraw p h q ε)
    (pe : 0 < ε) (s : Seam p r (ε^2/4)) {S : Set (Path A)} (ms : MeasurableSet S) :
    |(∫ x, chance S q x ∂p.μ) - p.μ.real S| ≤ 6*ε := by
  obtain ⟨V,small,banded⟩ := band h pe s
  let H v := (restore (n := n) v) ⁻¹' S
  have mh (v) : MeasurableSet (H v) := restore_m v ms
  let E v := outside p v (H v)
  let B := test Vᶜ
  let Q (F : Word A n → ℝ) (w : Word A n) := ∫ v, F v ∂q w
  have e : UnitTest E := fun v => outside_range _ _ _
  have b : UnitTest B := unit_test _
  have quo {F : Word A n → ℝ} (f : UnitTest F) : UnitTest (Q F) := fun _ => f.mean _
  have old : (∫ x, E (block 0 n x) ∂p.μ) = p.μ.real S := by
    unfold E
    rw [Seam.tower H p mh,←integral_indicator_one ms]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    simp only [Seam.event,H,Bridge.bit,indicator,mem_preimage,restore_exterior,unchanged,Pi.one_apply]
  have low : (∫ x, B (block 0 n x) ∂p.μ) ≤ ε := by
    rw [←integral_indicator_one ((measurable_block _ _) (Layer.measurable Vᶜ))] at small
    simpa only [B,test,indicator,mem_preimage,Pi.one_apply] using small
  have diff (w : Word A n) : |expected p S q w - Q E w| ≤ 2*ε + (B w + Q B w) := by
    rw [←add_assoc]
    refine averaged (UnitTest.integrable (F := fun v => outside p w (H v))
      (fun _ => outside_range _ _ _) _) (e.integrable _) (b.integrable _) ?_
    exact (close.retain w).mono fun v same => banded w v same _ (mh v)
  have bi := path_it p b
  have ci := path_it p (quo b)
  have z := averaged (c := 2*ε) (path_it p (expected_unit p S q)) (path_it p (quo e))
    (bi.add ci) (Eventually.of_forall fun x => diff (block 0 n x))
  simp only [Pi.add_apply] at z
  rw [integral_add bi ci] at z
  have ce := close.compare E e
  have cb := close.compare B b
  change |(∫ x, E (block 0 n x) ∂p.μ) - ∫ x, Q E (block 0 n x) ∂p.μ| ≤ ε at ce
  change |(∫ x, B (block 0 n x) ∂p.μ) - ∫ x, Q B (block 0 n x) ∂p.μ| ≤ ε at cb
  rw [old] at ce
  rw [evaluate p ms q]
  rw [abs_le] at ce cb z ⊢
  constructor <;> linarith only [low,z.1,z.2,ce.1,ce.2,cb.1,cb.2]

end CutOverlaps.History.Junction.Whirl
end

/-! A fixed right anchor represents all the rotations of a
component. Left Haar noise erases the remaining dependence. -/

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
variable {I : Type*} [Fintype I] {q : I → ℝ} {P : I → CompactTurn.kernel s} {U : Turn K}

omit [MeasurableSpace (Turn K)] [BorelSpace (Turn K)] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Countable A] [Fintype I] in
theorem same_label {w : I → Word A n}
    (hu : U ∈ hull s) (eq : ∀ i, q i ≠ 0 → turn s (w i) = (P i).val * U)
    (cnt : ∀ i, q i ≠ 0 → ∀ j, q j ≠ 0 → (List.ofFn (w i)).Perm (List.ofFn (w j)))
    (i : I) (hi : q i ≠ 0) (j : I) (hj : q j ≠ 0) :
    label s (w i) = label s (w j) := by
  refine (label_iff _ _).2 ⟨cnt i hi j hj,?_⟩
  rw [eq i hi,eq j hj]
  have m := Shuffle.conjugate ((hull s).inv_mem hu)
    ((CompactTurn.kernel s).mul_mem ((CompactTurn.kernel s).inv_mem (P i).property) (P j).property)
  simp only [inv_inv,mul_inv_rev,mul_assoc] at m ⊢
  exact m

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [IsProbabilityMeasure μ] in
theorem anchor {x y : Word A n} {g : CompactTurn.kernel s}
    {F : Word A n × Turn K → ℝ} (eq : turn s x = g.val * U)
    (flat : ∀ t, F (x,t) = F (y,t)) :
    average μ F x = ∫ z, F (y,z.val*U) ∂μ := by
  unfold average
  simp only [eq,flat,←mul_assoc]
  exact integral_mul_right_eq_self (fun z : CompactTurn.kernel s => F (y,z.val*U)) g

end CutOverlaps.History.Junction.Whirl
end

/-! Changing the redraw law off a small exceptional set. Paths
in the exceptional set may use any valid comparison row. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open Layer Bridge
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
variable {ε : ℝ}

theorem chance_event (S : Set (Path A)) (q : Word A n → Measure (Word A n))
    (x : Path A) :
    chance S q x = (q (block 0 n x)).real {v | replaceWord 0 v x ∈ S} := by
  rw [←test_mean]
  unfold chance
  apply integral_congr_ae
  exact Eventually.of_forall fun v => rfl

theorem replacement {h : r ≤ n} {q Q : Word A n → Measure (Word A n)}
    [∀ w, IsProbabilityMeasure (q w)] [∀ w, IsProbabilityMeasure (Q w)]
    (close : Redraw p h q ε) (pe : 0 < ε) (s : Seam p r (ε^2/4))
    {T : Set (Path A)} (mt : MeasurableSet T) (low : p.μ.real T ≤ ε)
    (agree : ∀ x ∉ T, Close (q (block 0 n x)) (Q (block 0 n x)) (9*ε))
    {S : Set (Path A)} (ms : MeasurableSet S) :
    |(∫ x, chance S Q x ∂p.μ) - p.μ.real S| ≤ 16*ε := by
  have eq (x) : |chance S Q x - chance S q x| ≤ 9*ε + test T x := by
    by_cases h : x ∈ T
    · rw [test,indicator_of_mem h,Pi.one_apply]
      have a := chance_unit S q x
      have b := chance_unit S Q x
      exact abs_le.mpr ⟨by linarith only [a.1,a.2,b.1,b.2,pe],
        by linarith only [a.1,a.2,b.1,b.2,pe]⟩
    rw [test,indicator_of_notMem h,add_zero,chance_event,chance_event]
    exact agree x h _
  have step := averaged (bounded (chance_m ms Q) (chance_unit S Q) p.μ)
    (bounded (chance_m ms q) (chance_unit S q) p.μ)
    (bounded (F := test T) (measurable_const.indicator mt) (unit_test T) p.μ)
    (Eventually.of_forall eq)
  rw [test,integral_indicator_one mt] at step
  exact (abs_sub_le _ (∫ x, chance S q x ∂p.μ) _).trans
    (by linarith only [step,low,lift_redraw close pe s ms])

end CutOverlaps.History.Junction.Whirl
end

/-! Normalize the finite posterior pointwise over Haar. The
chosen rotation has the conditional Haar law and hard support
at radius 2t. -/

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
variable {I : Type*} [Fintype I] {q : I → ℝ} {P : I → CompactTurn.kernel s} {U : Turn K}

variable [MeasurableSpace I] [MeasurableSingletonClass I]
    [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]

theorem posterior_row (h : Pollen.Tight μ t q P) (pt : 0 < t)
    (small : ∀ y, |broad μ t q P y - 1| ≤ ε) (pe : 0 < ε)
    (w : I → Word A n) (hu : U ∈ hull s)
    (eq : ∀ i, q i ≠ 0 → turn s (w i) = (P i).val * U)
    (cnt : ∀ i, q i ≠ 0 → ∀ j, q j ≠ 0 → (List.ofFn (w i)).Perm (List.ofFn (w j))) :
    ∃ ν ∈ choices μ (2*t) n, ∀ F : Word A n → ℝ, UnitTest F →
      (∫ v, F v ∂ν) ≤ Offer.mean q (F ∘ w) + 2*ε := by
  let f : CompactTurn.kernel s × I → Word A n × Turn K :=
    fun z => (w z.2,z.1.val * U)
  have mf : Measurable f := ((measurable_of_finite w).comp measurable_snd).prodMk
    ((measurable_subtype_coe.comp measurable_fst).mul measurable_const)
  let a := Pollen.posterior μ t q P
  have ma : ∀ i, Measurable (fun x => a x i) := fun i => (h.continuous i).measurable
  let ρ := (μ ⊗ₘ table a ma).map f
  haveI := table_markov ma h.post_law
  haveI pr : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map mf.aemeasurable
  have ev {F : Word A n × Turn K → ℝ} (m : Measurable F) (b : UnitTest F) :
      (∫ z, F z ∂ρ) = ∫ y, Offer.mean (a y) (fun i => F (w i, y.val * U)) ∂μ :=
    table_mean ma h.post_law mf m b
  refine ⟨ρ.map Prod.fst,⟨ρ,⟨pr,?_,?_⟩,rfl⟩,?_⟩
  · have m : MeasurableSet {z : Word A n × Turn K | dist (turn s z.1) z.2 ≤ 2*t} :=
      measurableSet_le (((measurable_of_countable (turn s)).comp measurable_fst).dist
        measurable_snd) measurable_const
    refine (ae_map_iff mf.aemeasurable m).2
      (table_live ma h.post_law _ (m.preimage mf) ?_)
    intro y i hi
    obtain ⟨nz,near⟩ := Pollen.live pt hi
    change dist (turn s (w i)) (y.val * U) ≤ 2*t
    rw [eq i nz]
    exact (Rotor.right _ _ _).le.trans near
  · intro F m b flat
    obtain ⟨j,nj⟩ : ∃ j, q j ≠ 0 := by
      by_contra! z
      have sum := h.prob.2
      simp only [z,Finset.sum_const_zero,zero_ne_one] at sum
    let v := fun y : CompactTurn.kernel s => F (w j, y.val * U)
    have same (i) (hi : q i ≠ 0) (g : Turn K) :
        F (w i,g) = F (w j,g) := flat _ _ (same_label hu eq cnt _ hi _ nj) _
    have left : (∫ z, F z ∂ρ) = ∫ y, v y ∂μ := by
      rw [ev m b]
      exact integral_congr_ae (Eventually.of_forall fun y =>
        constant_mean (h.post_law y) fun i nz => same i (Pollen.live pt nz).1 _)
    have right (i) (hi : q i ≠ 0) : average μ F (w i) = ∫ y, v y ∂μ :=
      anchor (eq i hi) (same i hi)
    have m' : Measurable (fun z : Word A n × Turn K => average μ F z.1) :=
      (measurable_of_countable (average μ F)).comp measurable_fst
    rw [left,ev m' (fun z => average_unit m b z.1)]
    refine Eq.trans ?_ (integral_congr_ae
      (g := fun _ => ∫ x, v x ∂μ) (Eventually.of_forall fun y =>
        constant_mean (h.post_law y) fun i nz => right i (Pollen.live pt nz).1)).symm
    simp
  intro F b
  have m : Measurable F := measurable_of_countable _
  have m' : Measurable (fun z : Word A n × Turn K => F z.1) := m.comp measurable_fst
  rw [integral_map measurable_fst.aemeasurable m.aestronglyMeasurable,ev m' (fun z => b z.1)]
  exact Dictionary.MetricCode.Whirl.posterior_mean h pe small (F ∘ w) (fun i => b _)

end CutOverlaps.History.Junction.Whirl
end

/-! Convert an independent product with sufficiently many spread
factors into a genuine labelled comparison, controlling every
bounded cost on the concatenated word. -/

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

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]
    [PreconnectedSpace (CompactTurn.kernel s)]

structure Accuracy (μ : Measure (CompactTurn.kernel s)) (u t ε : ℝ) (l : ℕ) : Prop where
  pos : 0 < t
  error : 0 < ε
  bound : ε ≤ 1/4
  window : ∃ η, Dictionary.MetricCode.Whirl.Sharp μ u t η ∧
    2 * (2 * (3/4:ℝ)^l + 8*η) ≤ ε^2

theorem trial (sharp : Accuracy μ u t ε l)
    (q : Fin k → Measure (Word A n)) (V : Finset (Fin k))
    (fin : ∀ i, FiniteLaw (q i)) (sp : ∀ i ∈ V, both μ u n (q i))
    (other : ∀ i ∉ V, ∃ w, q i = Measure.dirac w) (many : l+4 ≤ V.card) :
    ∃ ν ∈ choices μ (2*t) (k*n), ∀ F : Word A (k*n) → ℝ, UnitTest F →
      (∫ v, F v ∂ν) ≤ (∫ x, F (Layer.join x) ∂Measure.pi q) + 2*ε := by
  obtain ⟨S,h,ok,fix⟩ := Bridge.common q V (fun i hi => (sp i hi).1) other fin
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (fin i).1
  let f := fun _ : Fin k => Offer.readWord s ∘ (Subtype.val : S → Word A n)
  let b := fun i => Layer.atoms S (q i)
  have sl (i) : slot μ u (b i) (f i) (i ∈ V) := by
    by_cases hi : i ∈ V
    · exact WordTurn.label.slot (ok i hi) _
    obtain ⟨x,e⟩ := fix i hi
    unfold b
    rw [e]
    exact WordTurn.fixed hi x (word_mem s x.val)
  obtain ⟨_,U,P,hu,marked,read⟩ := WordTurn.move f b _ sl 1 (hull s).one_mem
  obtain ⟨η,window,price⟩ := sharp.window
  have close := Dictionary.MetricCode.Whirl.smooth window sharp.error price b P V many marked fix
  have tight : Pollen.Tight μ t (Offer.product b) (Pool.read P) :=
    ⟨Offer.product_law (fun i => Layer.atoms_law (h i)),fun y => (close y).trans sharp.bound⟩
  have nz (v : Fin k → S) (hv : Offer.product b v ≠ 0) (i) : b i (v i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hv i (Finset.mem_univ i)
  have eq (v : Fin k → S) (hv : Offer.product b v ≠ 0) :
      turn s (paste S v) = (Pool.read P v).val * U := by
    have a := (read v (nz v hv)).2
    rw [one_mul] at a
    rw [turn,←Shuffle.turn]
    change (Offer.readWord s (Layer.join (Subtype.val ∘ v))).unitaryPart = _
    rw [Bridge.read_join]
    exact a
  have cnt (i) : Counts (q i) := by
    by_cases hi : i ∈ V
    · exact (sp i hi).2
    obtain ⟨w,e⟩ := other i hi
    rw [e]
    exact Counts.dirac w
  have live (v : Fin k → S) (hv : Offer.product b v ≠ 0) (i) :
      q i {(v i).val} ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mp (nz v hv i)
  obtain ⟨ν,hν,cost⟩ := posterior_row tight sharp.pos close sharp.error (paste S) hu eq
    (fun v hv w hw => joined fun i => cnt i _ (live v hv i) _ (live w hw i))
  refine ⟨ν,hν,fun F hf => ?_⟩
  exact (cost F hf).trans_eq (congrArg (· + 2*ε) (product_mean h F))

end CutOverlaps.History.Junction.Whirl
end

/-! Every configuration with enough eligible collars admits
a joint word and rotation law whose first marginal is close to
independent redrawing, uniformly over sets. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open scoped ProbabilityTheory
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}

def redrawLaw (p : Law A) (h : r ≤ n) (w : Fin k → Word A n) :=
  (lottery (source p n) (Layer.edge h) w).map Layer.join

instance redraw_prob (p : Law A) (h : r ≤ n) (w : Fin k → Word A n) :
    IsProbabilityMeasure (redrawLaw p h w) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open Orbit CompactTurn Components Phase Past Past.Dynamic Past.Quotient Packet Module
open WordTurn Cone Sieve Forecast LocalRatio Bind

variable {K : Type*} [Fintype K] {s : A → RatioMark K}
    [MeasurableSpace (Turn K)] [BorelSpace (Turn K)]
    {μ : Measure (CompactTurn.kernel s)} [IsProbabilityMeasure μ]
    {u t ε δ : ℝ}
variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]
    [PreconnectedSpace (CompactTurn.kernel s)]

theorem row (h : r ≤ n) (sharp : Accuracy μ u t ε l) (w : Fin k → Word A n)
    (many : (2:ℝ)^(l+4+1) * Offer.decay (1/16) ^
      (Layer.slots (eligible p h (1/16) (both μ u)) w).card ≤ ε) :
    ∃ ρ, Coupled μ (2*t) ρ ∧ Close (redrawLaw p h w) (ρ.map Prod.fst) (9*ε) := by
  have test (F : Word A (k*n) → ℝ) (b : UnitTest F) :
      ∃ ν ∈ choices μ (2*t) (k*n), (∫ v, F v ∂ν) ≤ (∫ v, F v ∂redrawLaw p h w) + 3*ε := by
    let B := Layer.edge (A := A) h
    let q := fun i => draw (source p n) B (w i)
    let V := Layer.slots (eligible p h (1/16) (both μ u)) w
    let R := request r (both μ u) n
    have flexible : ∀ i ∈ V, Flexible (q i) (1/16) R := by
      intro i hi
      exact ready_draw (source p n) B (by norm_num : (0:ℝ) ≤ 1/16)
        (Finset.mem_filter.mp hi).2
    obtain ⟨y,J,fy,yes,other,card,le⟩ :=
      allocate R (by norm_num : (0:ℝ)<1/16) (by norm_num) sharp.bound
        (fun _ => inferInstance) flexible (G := fun x => F (Layer.join x)) (fun _ => b _) many
    obtain ⟨ν,hν,cost⟩ :=
      trial sharp y J fy (fun i hi => (yes i hi).2) other card
    refine ⟨ν,hν,(cost F b).trans ?_⟩
    rw [redrawLaw,integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    change _ ≤ (∫ v, F (Layer.join v) ∂Measure.pi q) + 3*ε
    linarith only [le]
  obtain ⟨_,⟨ρ,hρ,rfl⟩,ok⟩ := minimax choice_prob mixtures (mul_pos (by norm_num) sharp.error) test
  exact ⟨ρ,hρ,by rw [show 9*ε=3*(3*ε) by ring]; exact ok⟩

end CutOverlaps.History.Junction.Whirl
end

/-! Realize the independent collar redraws as a word kernel,
with stationarity error and deterministic retention of the outer
collar. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Whirl
open CutOverlaps.Dictionary.MetricCode
open Layer
variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    {k n m l r : ℕ} {p : Law A}
variable {ε : ℝ}

def baseline (p : Law A) (h : r ≤ n) (k : ℕ) (w : Word A (k*n)) :=
  redrawLaw p h (pieces k n w)

instance base_prob (p : Law A) (h : r ≤ n) (k : ℕ) (w : Word A (k*n)) :
    IsProbabilityMeasure (baseline p h k w) := redraw_prob _ _ _

theorem stationary (h : r ≤ n) (pk : 0 < k) (close : Redrawn p h k ε) :
    Redraw p (h.trans (Nat.le_mul_of_pos_left n pk)) (baseline p h k) ε := by
  constructor
  · cases k with
    | zero => omega
    | succ k =>
      let H := h.trans (Nat.le_mul_of_pos_left n pk)
      intro w
      unfold baseline redrawLaw
      refine (ae_map_iff (measurable_of_countable _).aemeasurable (Layer.measurable _)).2 ?_
      filter_upwards [lottery_keeps (source p n) (edge h) (pieces (k+1) n w)] with y e
      change edge H w = edge H (Layer.join y)
      have eq := edge_join h H (pieces (k+1) n w)
      rw [pieces_join] at eq
      rw [eq,edge_join h H y]
      exact congrArg₂ Prod.mk (congrArg Prod.fst (congrFun e 0).symm)
        (congrArg Prod.snd (congrFun e (Fin.last k)).symm)
  intro F b
  have le := close (fun y => F (Layer.join y)) (fun _ => b _)
  simp only [blocks_join] at le
  have e (x : Path A) :
      (∫ v, F v ∂baseline p h k (block 0 (k*n) x)) =
        redraw (source p n) (edge h) (fun y => F (Layer.join y)) (blocks k n x) := by
    rw [baseline,read_pieces,redrawLaw,integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  simp only [e]
  exact le

end CutOverlaps.History.Junction.Whirl
end

/-! A word-indexed family of comparison rows. The same row can
fill every exceptional configuration, because forbidden words are
allowed under the changed law. -/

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

structure Plan (p : Law A) (μ : Measure (CompactTurn.kernel s)) (n : ℕ) (δ ε : ℝ) where
  q : Word A n → Measure (Word A n × Turn K)
  rows : ∀ w, Coupled μ δ (q w)
  cost : ∀ S : Set (Path A), MeasurableSet S →
    |(∫ x, chance S (fun w => (q w).map Prod.fst) x ∂p.μ) - p.μ.real S| ≤ ε

variable [CompactSpace (CompactTurn.kernel s)] [μ.IsHaarMeasure]
    [PreconnectedSpace (CompactTurn.kernel s)]

theorem plan (h : r ≤ n) (pk : 0 < k) (sharp : Accuracy μ u t ε l)
    (seam : Bridge.Seam p r (ε^2/4)) (close : Redrawn p h k ε)
    (enough : ∀ T : Set (Word A n), 1/16 ≤ (source p n).real T →
      p.μ.real (failure T m k) ≤ ε)
    (budget : ∀ c ≥ m, (2:ℝ)^(l+4+1) * Offer.decay (1/16) ^ c ≤ ε)
    (rich : Rich p r n (1/8) (both μ u)) :
    Nonempty (Plan p μ (k*n) (2*t) (16*ε)) := by
  let U := eligible p h (1/16) (both μ u)
  have mass : 1/16 ≤ (source p n).real U := by
    convert (available p h (by norm_num : (0:ℝ)<1/8) rich).le using 1 <;> norm_num [U]
  have low := enough U mass
  let good (w : Word A (k*n)) := m ≤ (Layer.slots U (pieces k n w)).card
  have many (x : Path A) : x ∉ failure U m k → good (block 0 (k*n) x) := by
    intro hx
    unfold good
    rw [read_pieces]
    exact le_of_not_gt hx
  obtain ⟨x,hx⟩ : ∃ x, x ∉ failure U m k := by
    by_contra! all
    rw [eq_univ_of_forall all,probReal_univ] at low
    linarith only [low,sharp.bound]
  have some (w : Word A (k*n)) (a : good w) :
      ∃ ρ, Coupled μ (2*t) ρ ∧ Close (baseline p h k w) (ρ.map Prod.fst) (9*ε) :=
    row h sharp (pieces k n w) (budget _ a)
  obtain ⟨ρ,hρ,_⟩ := some _ (many x hx)
  have all (w : Word A (k*n)) :
      ∃ ν, Coupled μ (2*t) ν ∧
        (good w → Close (baseline p h k w) (ν.map Prod.fst) (9*ε)) := by
    by_cases a : good w
    · obtain ⟨ν,hν,e⟩ := some w a
      exact ⟨ν,hν,fun _ => e⟩
    exact ⟨ρ,hρ,fun h => (a h).elim⟩
  choose q coupled cost using all
  haveI : ∀ w, IsProbabilityMeasure (q w) := fun w => (coupled w).prob
  haveI : ∀ w, IsProbabilityMeasure ((q w).map Prod.fst) := fun _ =>
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  refine ⟨q,coupled,fun S ms => ?_⟩
  exact replacement (Q := fun w => (q w).map Prod.fst) (stationary h pk close)
    sharp.error seam (failure_m _ _ _) low (fun z hz => cost _ (many z hz)) ms

end CutOverlaps.History.Junction.Whirl
end
