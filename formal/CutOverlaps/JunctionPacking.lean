import CutOverlaps.JunctionCollar
import CutOverlaps.RotationInduction
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite trial laws for a stationary process on a countable
alphabet. Forbidden words are allowed. Edges are part of each
trial's support condition, never part of the source hypothesis. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

def source (p : Law A) (n : ℕ) := p.μ.map (block 0 n)

instance source_prob (p : Law A) (n : ℕ) : IsProbabilityMeasure (source p n) :=
  Measure.isProbabilityMeasure_map (measurable_block _ _).aemeasurable

def FiniteLaw (q : Measure X) :=
  IsProbabilityMeasure q ∧ Set.Finite {x | q {x} ≠ 0}

def edge (h : r ≤ n) (w : Word A n) : Word A r × Word A r :=
  (fun i => w ⟨i.val,i.isLt.trans_le h⟩,fun i => w ⟨n-r+i.val,by omega⟩)

def Good (r : ℕ) (q : Measure (Word A n)) :=
  ∃ h : r ≤ n, ∃ e : Word A r × Word A r, ∀ w, q {w} ≠ 0 → edge h w = e

abbrev Property (A : Type*) [MeasurableSpace A] := (n : ℕ) → Measure (Word A n) → Prop

def Rich (p : Law A) (r n : ℕ) (t : ℝ) (P : Property A) :=
  ∀ T, (source p n).real T ≤ t →
    ∃ q, FiniteLaw q ∧ Good r q ∧ P n q ∧ q T = 0

def join (w : Fin k → Word A n) : Word A (k*n) :=
  fun i => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def Advances (P Q : Property A) (l : ℕ) :=
  ∀ {n k : ℕ}, 0 < n → 0 < k → ∀ (q : Fin k → Measure (Word A n)) (V : Finset (Fin k)),
    (∀ i, FiniteLaw (q i)) → (∀ i ∈ V, P n (q i)) →
    (∀ i ∉ V, ∃ w, q i = Measure.dirac w) → l ≤ V.card →
    ∀ v, FiniteLaw v → v ≤ (2 : ℝ≥0∞) • (Measure.pi q).map join → Q (k*n) v

def Seed (p : Law A) (P : Property A) :=
  ∃ t : ℝ, 0 < t ∧ ∀ r, ∃ n, 2*r ≤ n ∧ 0 < n ∧ Rich p r n t P

omit [MeasurableSpace A] in
theorem join_at (w : Fin k → Word A n) (i : Fin k) (a : Fin n) :
    join w (finProdFinEquiv (i,a)) = w i a := by
  simp [join]

omit [MeasurableSpace A] in
theorem join_inj : Function.Injective (join (A := A) (n := n) (k := k)) := by
  intro w v e
  funext i a
  rw [←join_at w,←join_at v,e]

end CutOverlaps.History.Junction.Layer
end

/-! A finite menu of admissible laws. The mixture is dominated on
every measurable set by a fixed multiple of the true word law. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

open CutOverlaps.Dictionary.MetricCode

structure Ensemble (p : Law A) (n : ℕ) (P : Property A) where
  k : ℕ
  a : Fin k → ℝ
  q : Fin k → Measure (Word A n)
  weights : Offer.law a
  prob : ∀ i, FiniteLaw (q i)
  good : ∀ i, P n (q i)
  bound : (∑ i, ENNReal.ofReal (a i) • q i) ≤ (16 : ℝ≥0∞) • source p n

namespace Ensemble
variable {p : Law A} {P : Property A} (E : Ensemble p n P)

def blend := ∑ i, ENNReal.ofReal (E.a i) • E.q i

theorem blend_le : E.blend ≤ (16 : ℝ≥0∞) • source p n := E.bound

theorem blend_apply (S : Set (Word A n)) :
    E.blend S = ∑ i, ENNReal.ofReal (E.a i) * E.q i S := by
  simp only [blend,Measure.finset_sum_apply,Measure.smul_apply,smul_eq_mul]

instance blend_prob : IsProbabilityMeasure E.blend := by
  letI : ∀ i, IsProbabilityMeasure (E.q i) := fun i => (E.prob i).1
  refine ⟨?_⟩
  rw [E.blend_apply]
  simp only [measure_univ,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => E.weights.1 i),E.weights.2,ENNReal.ofReal_one]

end Ensemble
end CutOverlaps.History.Junction.Layer
end

/-! Bounded real tests and support on a countable space. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

def UnitTest (F : X → ℝ) := ∀ x, F x ∈ Icc (0:ℝ) 1

theorem measurable (T : Set X) : MeasurableSet T := (to_countable T).measurableSet

theorem UnitTest.integrable (h : UnitTest F) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable F μ := Bridge.unit_int (measurable_of_countable _) fun x =>
      (abs_of_nonneg (h x).1).le.trans (h x).2

theorem UnitTest.mean (h : UnitTest F) (μ : Measure X) [IsProbabilityMeasure μ] :
    (∫ x, F x ∂μ) ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg (fun x => (h x).1),?_⟩
  simpa using integral_mono (h.integrable μ) (integrable_const (1:ℝ)) (fun x => (h x).2)

def test (T : Set X) := T.indicator (1 : X → ℝ)

omit [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem unit_test (T : Set X) : UnitTest (test T) := by
  intro x
  by_cases h : x ∈ T <;> simp [test,h]

theorem test_mean (μ : Measure X) (T : Set X) :
    (∫ x, test T x ∂μ) = μ.real T := integral_indicator_one (measurable _)

omit [IsProbabilityMeasure μ] [Countable X] [MeasurableSingletonClass X] in
theorem out_of_null {T : Set X} (h : μ T = 0) (x : X) (hx : μ {x} ≠ 0) : x ∉ T :=
  fun h' => hx (measure_mono_null (singleton_subset_iff.mpr h') h)

omit [IsProbabilityMeasure μ] [MeasurableSingletonClass X] in
theorem null_of_out {T : Set X} (h : ∀ x, μ {x} ≠ 0 → x ∉ T) : μ T = 0 := by
  simpa using ae_iff.mp (ae_iff_of_countable.mpr h)

omit [MeasurableSingletonClass X] in
theorem positive_atom (μ : Measure X) [IsProbabilityMeasure μ] : ∃ x, μ {x} ≠ 0 :=
  (show ∀ᵐ x ∂μ, μ {x} ≠ 0 from ae_iff_of_countable.mpr fun _ h => h).exists

omit [Countable X] in
theorem FiniteLaw.single (x : X) : FiniteLaw (Measure.dirac x) := by
  refine ⟨inferInstance,(finite_singleton x).subset ?_⟩
  intro y h
  by_contra bad
  have ne : x ≠ y := (show y ≠ x from bad).symm
  exact h (by simp [ne])

end CutOverlaps.History.Junction.Layer
end

/-! Greedy packing for a subprobability. Use the original masses
of the retained atoms and normalize only the final mixture. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {X : Type*} {t : ℝ}

open CutOverlaps.Dictionary.MetricCode

variable [Fintype X] {u : X → ℝ} {R : (X → ℝ) → Prop}

open CutOverlaps.Dictionary.MetricCode.Offer

theorem subpack (nn : ∀ x, 0 ≤ u x) (yes : rich u t R) :
    ∃ v, assembled R v ∧ v ≤ u ∧ t ≤ ∑ x, v x := by
  let A (n : ℕ) := ∃ v, assembled R v ∧ v ≤ u ∧ (room u v).card = n
  have live : ∃ n, A n := ⟨_,0,assembled.zero _,nn,rfl⟩
  obtain ⟨v,hv,le,eq⟩ := Nat.find_spec live
  refine ⟨v,hv,le,le_of_not_gt fun low => ?_⟩
  obtain ⟨w,hw,bound,less⟩ := improve yes hv le low
  exact (not_le_of_gt (less.trans_eq eq)) (Nat.find_min' live ⟨w,hw,bound,rfl⟩)

theorem packing (nn : ∀ x, 0 ≤ u x) (yes : rich u (1/16) R) :
    ∃ (k : ℕ) (a : Fin k → ℝ) (q : Fin k → X → ℝ),
      law a ∧ (∀ i, R (q i)) ∧ ∀ x, mix a q x ≤ 16*u x := by
  obtain ⟨_,⟨k,a,q,ha,lawful,good,rfl⟩,le,low⟩ := subpack nn yes
  rw [mix_total lawful] at low
  let M := ∑ i, a i
  have pos : 0 < M := lt_of_lt_of_le (by norm_num) low
  let b := fun i => a i / M
  have hb : law b := by
    refine ⟨fun i => div_nonneg (ha i) pos.le,?_⟩
    unfold b
    rw [←Finset.sum_div]
    exact div_self pos.ne'
  refine ⟨k,b,q,hb,good,fun x => ?_⟩
  have eq : mix b q x = mix a q x / M := by
    unfold mix b
    simp only [div_mul_eq_mul_div,Finset.sum_div]
  rw [eq,div_le_iff₀ pos]
  refine (le x).trans ?_
  change 1/16 ≤ M at low
  linarith only [mul_le_mul_of_nonneg_left low (nn x)]

end CutOverlaps.History.Junction.Layer
end

/-! Condition on a countable label. On a null fibre we retain the
input point. Thus every redraw preserves the label, with no global
positivity assumption and no choice of impossible continuations. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable (μ) (B : X → Y)

def fibre (B : X → Y) (y : Y) := {x | B x = y}

def kernel (μ : Measure X) (B : X → Y) (y : Y) :=
  ProbabilityTheory.cond μ (fibre B y)

def draw (x : X) :=
  if μ (fibre B (B x)) = 0 then Measure.dirac x else kernel μ B (B x)

omit [Countable X] [MeasurableSingletonClass X] in
instance draw_prob (x : X) : IsProbabilityMeasure (draw μ B x) := by
  unfold draw
  split
  · infer_instance
  next h => exact ProbabilityTheory.cond_isProbabilityMeasure h

omit [Countable X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem draw_eq {x : X} (live : μ {x} ≠ 0) : draw μ B x = kernel μ B (B x) :=
  if_neg (show μ (fibre B (B x)) ≠ 0 from fun bad => out_of_null bad x live rfl)

omit [IsProbabilityMeasure μ] in
theorem draw_keeps (x : X) : ∀ᵐ y ∂draw μ B x, B y = B x := by
  unfold draw
  split
  · simp
  next h =>
    apply ae_iff.mpr
    rw [kernel,ProbabilityTheory.cond_apply (measurable _)]
    have e : fibre B (B x) ∩ {y | ¬ B y = B x} = ∅ :=
      eq_empty_of_forall_notMem fun _ h => h.2 h.1
    rw [e,measure_empty,mul_zero]

variable [Countable Y]

theorem tower (F : X → ℝ) (int : Integrable F μ)
    (av : Integrable (fun x => ∫ y, F y ∂draw μ B x) μ) :
    (∫ x, ∫ y, F y ∂draw μ B x ∂μ) = ∫ x, F x ∂μ := by
  have all : (⋃ y, fibre B y) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨B x,rfl⟩
  have dis : Pairwise (Function.onFun Disjoint (fibre B)) := by
    intro y z h
    exact disjoint_left.mpr fun x hy hz => h ((show B x = y from hy).symm.trans hz)
  rw [←setIntegral_univ,←setIntegral_univ (μ := μ) (f := F),←all,
    integral_iUnion (fun _ => measurable _) dis av.integrableOn,
    integral_iUnion (fun _ => measurable _) dis int.integrableOn]
  apply tsum_congr
  intro y
  by_cases z : μ (fibre B y) = 0
  · rw [Measure.restrict_eq_zero.mpr z]
    simp
  have nz : μ.real (fibre B y) ≠ 0 := (measureReal_ne_zero_iff (measure_ne_top _ _)).mpr z
  have e (x) (hx : x ∈ fibre B y) : draw μ B x = kernel μ B y := by
    rw [draw,show B x = y from hx,if_neg z]
  rw [setIntegral_congr_fun (f := fun x => ∫ y, F y ∂draw μ B x)
    (g := fun _ => ∫ y', F y' ∂kernel μ B y) (measurable (fibre B y))
    (fun x hx => by dsimp only; rw [e x hx]),setIntegral_const,kernel,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,mul_inv_cancel₀ nz,one_mul]

end CutOverlaps.History.Junction.Layer
end

/-! Splitting a finite product in either order. The individual
spaces are merely countable. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable {G : (Fin (k+1) → X) → ℝ}

variable (q : Fin (k+1) → Measure X) [∀ i, IsProbabilityMeasure (q i)]

omit [Countable X] [MeasurableSingletonClass X] in
theorem uncons (G : (Fin (k+1) → X) → ℝ) :
    (∫ w, G w ∂Measure.pi q) = ∫ p : X × (Fin k → X), G (Fin.cons p.1 p.2)
      ∂(q 0).prod (Measure.pi (fun i : Fin k => q i.succ)) := by
  rw [← ((measurePreserving_piFinSuccAbove q 0).symm).integral_comp']
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
    Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]

theorem pi_head (u : UnitTest G) :
    (∫ w, G w ∂Measure.pi q) =
      ∫ x, ∫ y, G (Fin.cons x y) ∂Measure.pi (fun i : Fin k => q i.succ) ∂q 0 := by
  rw [uncons q G]
  have h : UnitTest (fun z : X × (Fin k → X) => G (Fin.cons z.1 z.2)) :=
    fun _ => u _
  exact integral_prod _ (h.integrable _)

theorem pi_tail (u : UnitTest G) :
    (∫ w, G w ∂Measure.pi q) =
      ∫ y, ∫ x, G (Fin.cons x y) ∂q 0 ∂Measure.pi (fun i : Fin k => q i.succ) := by
  rw [uncons q G]
  have h : UnitTest (fun z : X × (Fin k → X) => G (Fin.cons z.1 z.2)) :=
    fun _ => u _
  exact integral_prod_symm _ (h.integrable _)

end CutOverlaps.History.Junction.Layer
end

/-! Test a block and a later stretch separated by a gap of one
full block. The second test may use the entire future. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

def Mixes (n : ℕ) (δ : ℝ) :=
  ∀ S : Set (Bridge.Ends A), MeasurableSet S →
    |p.μ.real (Bridge.ends n ⁻¹' S) - (p.μ.prod p.μ).real (Bridge.split ⁻¹' S)| ≤ δ

def previous (n : ℕ) (x : Stream A) : Word A n := fun i => x (n-1-i.val)

omit [Countable A] [MeasurableSingletonClass A] in
theorem previous_m (n : ℕ) : Measurable (previous (A := A) n) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

omit [Countable A] [MeasurableSingletonClass A] [MeasurableSpace A] in
theorem previous_eq (n : ℕ) (x : Path A) :
    previous n (past (shift n x)) = block 0 n x := by
  funext i
  change x ((-((n-1-i.val:ℕ):ℤ)-1)+n) = x ((0:ℕ)+i.val)
  congr 1
  omega

theorem before (T : Set (Word A n)) :
    p.μ.real {x | previous n (past x) ∈ T} = (source p n).real T := by
  rw [source,map_measureReal_apply (measurable_block _ _) (measurable _)]
  have m := ((previous_m n).comp past_m) (measurable T)
  change p.μ.real ((previous n ∘ past) ⁻¹' T) = _
  rw [←(p.moves n).measureReal_preimage m.nullMeasurableSet]
  exact congrArg _ (Set.ext fun x => by simp only [mem_preimage,Function.comp_apply,previous_eq])

theorem gap (mix : Mixes p n δ) (T : Set (Word A n)) {U : Set (Stream A)}
    (mU : MeasurableSet U) :
    p.μ.real {x | block 0 n x ∈ T ∧ future (shift (↑(n+n:ℕ)) x) ∈ U} ≤
      (source p n).real T * p.μ.real (future ⁻¹' U) + δ := by
  let S := (previous n ⁻¹' T) ×ˢ U
  have ms : MeasurableSet S := ((previous_m n) (measurable T)).prod mU
  have e : shift (n:ℤ) ⁻¹' (Bridge.ends n ⁻¹' S) =
      {x | block 0 n x ∈ T ∧ future (shift (↑(n+n:ℕ)) x) ∈ U} := by
    ext x
    have eq : shift n (shift n x) = shift (↑(n+n:ℕ)) x := by
      funext i
      simp only [shift]
      congr 1
      omega
    change previous n (past (shift n x)) ∈ T ∧ future (shift n (shift n x)) ∈ U ↔ _
    rw [previous_eq,eq]
    rfl
  rw [←e,(p.moves n).measureReal_preimage ((Bridge.ends_m n) ms).nullMeasurableSet]
  have w := (abs_le.mp (mix _ ms)).2
  have r : Bridge.split ⁻¹' S =
      {x | previous n (past x) ∈ T} ×ˢ (future ⁻¹' U) := rfl
  rw [r,measureReal_def (p.μ.prod p.μ),Measure.prod_prod,ENNReal.toReal_mul,
    ←measureReal_def,←measureReal_def,before] at w
  linarith only [w]

end CutOverlaps.History.Junction.Layer
end

/-! A countable law admits a finite set of almost full mass.
Use its original subprobability on this set without rescaling. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

open CutOverlaps.Dictionary.MetricCode
variable {R : Measure X → Prop}

theorem cutoff (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ S : Finset X, μ.real (↑S : Set X)ᶜ ≤ 1/16 := by
  let f : Finset X → Set X := fun S => ↑S
  have mono : Monotone f := fun _ _ h => Finset.coe_subset.mpr h
  have all : (⋃ S, f S) = univ := eq_univ_of_forall fun x =>
    mem_iUnion.mpr ⟨{x},Finset.mem_singleton_self x⟩
  have a := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [all,measure_univ] at a
  have b := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp a
  rw [ENNReal.toReal_one] at b
  obtain ⟨S,hs⟩ := (b.eventually_const_lt (by norm_num : (15:ℝ)/16 < 1)).exists
  refine ⟨S,?_⟩
  change 15/16 < μ.real (↑S) at hs
  rw [measureReal_compl (measurable _),probReal_univ]
  linarith

def atoms (S : Finset X) (μ : Measure X) (x : S) := μ.real {x.val}

omit [Countable X] in
theorem atoms_law {S : Finset X} (z : μ (↑S : Set X)ᶜ = 0) :
    Offer.law (atoms S μ) := by
  let f : S → Set X := fun x => {x.val}
  have all : (⋃ x, f x) = ↑S := by
    ext x
    exact ⟨fun h => by
      obtain ⟨y,e⟩ := mem_iUnion.mp h
      exact (show x = y.val from e).symm ▸ y.property,
      fun h => mem_iUnion.mpr ⟨⟨x,h⟩,rfl⟩⟩
  have dis : Pairwise (Function.onFun Disjoint f) := fun _ _ h =>
    disjoint_singleton.mpr (fun e => h (Subtype.ext e))
  have h := measureReal_iUnion_fintype (μ := μ) dis (fun _ => measurableSet_singleton _)
  rw [all] at h
  refine ⟨fun _ => measureReal_nonneg,h.symm.trans ?_⟩
  have u := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr z
  rw [measureReal_compl (Finset.measurableSet _),probReal_univ] at u
  linarith

omit [Countable X] [MeasurableSingletonClass X] in
theorem atoms_cost (S : Finset X) (T : Set S) (μ : Measure X) [IsProbabilityMeasure μ] :
    μ.real (Subtype.val '' T) ≤ Offer.cost (atoms S μ) T := by
  let f : S → Set X := fun i => if i ∈ T then {i.val} else ∅
  have sub : Subtype.val '' T ⊆ ⋃ i ∈ Finset.univ, f i := by
    rintro _ ⟨i,hi,rfl⟩
    exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,by simp [f,hi]⟩
  apply (measureReal_mono (μ := μ) sub (measure_ne_top _ _)).trans
  apply (measureReal_biUnion_finset_le Finset.univ f).trans_eq
  unfold Offer.cost
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i ∈ T <;> simp [f,h,atoms]

end CutOverlaps.History.Junction.Layer
end

/-! A single test can collect all exceptional sets chosen in the
individual fibres. This is also valid when some fibres are null. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable (μ) (B : X → Y)

variable [Countable Y]

theorem tower_test (T : Set X) :
    (∫ x, (draw μ B x).real T ∂μ) = μ.real T := by
  let F x := (draw μ B x).real T
  have h : UnitTest F := fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
  have av : Integrable (fun x => ∫ y, test T y ∂draw μ B x) μ := by
    simp only [test_mean]
    exact h.integrable μ
  simpa only [test_mean] using tower μ B (test T) ((unit_test T).integrable μ) av

theorem collect (T : Y → Set X)
    (cheap : ∀ y, (kernel μ B y).real (T y) ≤ s) :
    μ.real {x | x ∈ T (B x)} ≤ s := by
  let U := {x | x ∈ T (B x)}
  let f x := (draw μ B x).real U
  have u : UnitTest f := fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
  have low : ∀ᵐ x ∂μ, f x ≤ s := by
    apply ae_iff_of_countable.mpr
    intro x hx
    have e : f x = (draw μ B x).real (T (B x)) := by
      unfold f
      rw [←test_mean,←test_mean]
      apply integral_congr_ae
      filter_upwards [draw_keeps μ B x] with y hy
      simp [test,Set.indicator,U,hy]
    rw [e,draw_eq μ B hx]
    exact cheap _
  have h := integral_mono_ae (u.integrable μ) (integrable_const _ : Integrable (fun _ => s) μ) low
  unfold f at h
  rwa [tower_test,integral_const,probReal_univ,one_smul] at h

def Flexible (q : Measure X) (s : ℝ) (P : Measure X → Prop) :=
  ∀ T : Set X, q.real T ≤ s → ∃ v, FiniteLaw v ∧ P v ∧ v T = 0

def ready (μ : Measure X) (B : X → Y) (s : ℝ) (P : Measure X → Prop) :=
  {x | Flexible (kernel μ B (B x)) s P}

omit [Countable Y] [Countable X] [MeasurableSingletonClass X] [IsProbabilityMeasure μ] in
theorem ready_draw {P : Measure X → Prop} (hs : 0 ≤ s)
    {x : X} (h : x ∈ ready μ B s P) :
    Flexible (draw μ B x) s P := by
  unfold draw
  split
  next z =>
    have zero : kernel μ B (B x) = 0 := by
      rw [kernel,ProbabilityTheory.cond,Measure.restrict_eq_zero.mpr z,smul_zero]
    obtain ⟨v,hv,_,fail⟩ := h univ (by rw [zero]; simpa using hs)
    haveI := hv.1
    exact False.elim (one_ne_zero (measure_univ.symm.trans fail))
  exact h

end CutOverlaps.History.Junction.Layer
end

/-! The concatenation rule is used only with finite trial laws.
Its cost control survives the last conditioning step. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A X Y Z : Type*} [MeasurableSpace A] [MeasurableSpace X]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable X] [MeasurableSingletonClass X]
variable {μ : Measure X} [IsProbabilityMeasure μ] {F : X → ℝ}

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

omit [Countable X] [MeasurableSingletonClass X] in
theorem pi_live (q : Fin k → Measure X) [∀ i, IsProbabilityMeasure (q i)]
    {w : Fin k → X} (hw : Measure.pi q {w} ≠ 0) (i : Fin k) :
    q i {w i} ≠ 0 := by
  rw [Measure.pi_singleton] at hw
  exact Finset.prod_ne_zero_iff.mp hw i (Finset.mem_univ _)

omit [Countable X] [MeasurableSingletonClass X] in
theorem FiniteLaw.pi {q : Fin k → Measure X} (f : ∀ i, FiniteLaw (q i)) :
    FiniteLaw (Measure.pi q) := by
  haveI : ∀ i, IsProbabilityMeasure (q i) := fun i => (f i).1
  exact ⟨inferInstance,(Set.Finite.pi' (fun i => (f i).2)).subset fun _ hw => pi_live q hw⟩

omit [IsProbabilityMeasure μ] in
theorem map_live {B : X → Y} {y : Y} (hy : μ.map B {y} ≠ 0) :
    ∃ x, μ {x} ≠ 0 ∧ B x = y := by
  by_contra! no
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton y)] at hy
  exact hy (null_of_out (fun x hx => no x hx))

omit [IsProbabilityMeasure μ] in
theorem FiniteLaw.map (h : FiniteLaw μ) (B : X → Y) : FiniteLaw (μ.map B) := by
  haveI := h.1
  refine ⟨Measure.isProbabilityMeasure_map (measurable_of_countable B).aemeasurable,
    (h.2.image B).subset ?_⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := map_live (μ := μ) (B := B) (y := y) hy
  exact ⟨x,hx,e⟩

omit [IsProbabilityMeasure μ] [Countable X] [MeasurableSingletonClass X] in
theorem dominated_live {ν : Measure X} {c : ℝ≥0∞}
    (h : ν ≤ c • μ) {x : X} (hx : ν {x} ≠ 0) : μ {x} ≠ 0 := by
  intro z
  apply hx
  exact nonpos_iff_eq_zero.mp ((h {x}).trans_eq (by rw [Measure.smul_apply,z,smul_zero]))

omit [IsProbabilityMeasure μ] in
theorem trim (f : FiniteLaw μ) {T : Set X} (low : μ.real T ≤ 1/2) :
    ∃ ν, FiniteLaw ν ∧ ν ≤ (2:ℝ≥0∞) • μ ∧ ν T = 0 := by
  haveI := f.1
  have big : 1/2 ≤ μ.real Tᶜ := by
    rw [measureReal_compl (measurable _),probReal_univ]
    linarith
  have live : μ Tᶜ ≠ 0 :=
    (measureReal_ne_zero_iff (measure_ne_top _ _)).mp ((by norm_num : (0:ℝ) < 1/2).trans_le big).ne'
  have inv : (μ Tᶜ)⁻¹ ≤ 2 := by
    apply (ENNReal.inv_le_iff_le_mul (fun _ => live) (fun _ => by norm_num)).mpr
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.mul_ne_top (measure_ne_top _ _)
      (by norm_num))).mp
    rw [ENNReal.toReal_one,ENNReal.toReal_mul,←measureReal_def]
    norm_num
    linarith
  have cap : ProbabilityTheory.cond μ Tᶜ ≤ (2:ℝ≥0∞) • μ := by
    apply Measure.le_iff.mpr
    intro S _
    rw [ProbabilityTheory.cond_apply (measurable _), Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul' inv (measure_mono inter_subset_right)
  refine ⟨_,⟨ProbabilityTheory.cond_isProbabilityMeasure live,
    f.2.subset (fun _ h => dominated_live cap h)⟩,cap,?_⟩
  rw [ProbabilityTheory.cond_apply (measurable _),compl_inter_self,measure_empty,mul_zero]

end CutOverlaps.History.Junction.Layer
end

/-! If an edge event has uniformly positive probability then
avoiding it on alternate blocks is exponentially unlikely, up
to the beta-mixing error accumulated over the sampled blocks. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Layer

variable {A : Type*} [MeasurableSpace A]
variable {m n k r j l : ℕ} {s t a b ε δ : ℝ}

variable [Countable A] [MeasurableSingletonClass A]
variable (p : Law A) {P Q : Property A}

variable {T : Set (Word A n)}

def probe (n i : ℕ) (y : Stream A) : Word A n := fun a => y (2*i*n+a.val)

def misses (T : Set (Word A n)) (m : ℕ) :=
  {y : Stream A | ∀ i < m, probe n i y ∉ T}

theorem misses_m (T : Set (Word A n)) (m : ℕ) : MeasurableSet (misses T m) := by
  simp only [misses,setOf_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have u : Measurable (probe (A := A) n i) :=
    measurable_pi_lambda _ fun _ => measurable_pi_apply _
  exact u (measurable T).compl

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem probe_eq (i : ℕ) (x : Path A) : probe n i (future x) = block (2*i*n) n x := by
  funext a
  simp [probe,future_at,block,add_comm]

omit [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] in
theorem break_misses (T : Set (Word A n)) (m : ℕ) :
    future ⁻¹' misses T (m+1) =
      {x | block 0 n x ∈ Tᶜ ∧ future (shift (↑(n+n:ℕ)) x) ∈ misses T m} := by
  ext x
  have a : probe n 0 (future x) = block 0 n x := by simp [probe_eq]
  have s (i) : probe n (i+1) (future x) = probe n i (future (shift (↑(n+n:ℕ)) x)) := by
    funext j
    simp only [probe,future_at,shift]
    congr 1
    push_cast
    ring
  constructor
  · intro h
    have u : ∀ i < m+1, probe n i (future x) ∉ T := h
    exact ⟨a ▸ u 0 (Nat.succ_pos m),fun i hi => (s i) ▸ u (i+1) (Nat.succ_lt_succ hi)⟩
  intro h i hi
  cases i with
  | zero => rw [a]; exact h.1
  | succ i => rw [s]; exact h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem rare_misses (mix : Mixes p n δ) (nn : 0 ≤ δ) (ht : 0 < t)
    (high : t ≤ (source p n).real T) (m : ℕ) :
    p.μ.real (future ⁻¹' misses T m) ≤ (1-t)^m + m*δ := by
  have nonneg := sub_nonneg.mpr (high.trans measureReal_le_one)
  induction m with
  | zero => simpa using (measureReal_le_one (μ := p.μ) (s := future ⁻¹' misses T 0))
  | succ m ih =>
    rw [break_misses]
    apply (gap p mix Tᶜ (misses_m T m)).trans
    rw [measureReal_compl (measurable T),probReal_univ]
    apply (add_le_add_left
      (mul_le_mul (sub_le_sub_left high 1) ih measureReal_nonneg nonneg) δ).trans
    rw [pow_succ',Nat.cast_succ]
    linarith only [mul_nonneg ht.le (mul_nonneg (Nat.cast_nonneg m) nn)]

end CutOverlaps.History.Junction.Layer
end
