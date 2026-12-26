import CutOverlaps.PassageWeights
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! The two-torus in multiplicative notation. The increments are (a,0) and (a,b) modulo one, indexed by the same two fair bits used for the sign example. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Torus

open Coin Multiplicative Examples

variable {a b : ℝ}

abbrev T := Multiplicative (AddCircle (1:ℝ))
abbrev Plane := T × T

scoped instance circleMeasurable : MeasurableSpace T := borel T
scoped instance circleBorel : BorelSpace T := ⟨rfl⟩

scoped instance circle_infinite : Infinite T := by
  letI : Infinite (Ico (0:ℝ) (0+1)) := infinite_coe_iff.mpr (Ico_infinite (by norm_num))
  exact Infinite.of_surjective ((AddCircle.equivIco (1:ℝ) 0) ∘ (toAdd : T → _))
    ((AddCircle.equivIco (1:ℝ) 0).surjective.comp toAdd.surjective)

def point (a : ℝ) : T := ofAdd (a : AddCircle (1:ℝ))

def increment (a b : ℝ) (i : Bit) : Plane := (point a,if i = 0 then 1 else point b)

theorem multiples (h : Irrational a) : DenseRange (fun i : ℤ => point a ^ i) := by
  have d : DenseRange (fun i : ℤ => i • (a : AddCircle (1:ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using h)
  have c : Continuous (ofAdd : AddCircle (1:ℝ) → T) := continuous_id
  simpa only [Function.comp_def,ofAdd_zsmul,point] using ofAdd.surjective.denseRange.comp d c

theorem line_mem {H : Subgroup Plane} (c : IsClosed (H : Set Plane))
    (h : Irrational b) (e : ((1: T),point b) ∈ H) (y : T) : ((1:T),y) ∈ H := by
  have s : IsClosed {z : T | ((1:T),z) ∈ H} :=
    c.preimage (continuous_const.prodMk continuous_id)
  refine (multiples h).induction_on (p := fun z => ((1:T),z) ∈ H) y s ?_
  intro k
  have eq : ((1:T),point b) ^ k = ((1:T),point b ^ k) := by
    apply Prod.ext
    · exact (map_zpow (MonoidHom.fst T T) ((1:T),point b) k).trans (one_zpow k)
    exact map_zpow (MonoidHom.snd T T) ((1:T),point b) k
  rw [←eq]
  exact H.zpow_mem e _

theorem line_difference (a b : ℝ) :
    increment a b 1 * (increment a b 0)⁻¹ = ((1:T),point b) := by
  simp [increment,Prod.mk_mul_mk]

theorem generated (ha : Irrational a) (hb : Irrational b) :
    Dense (Subgroup.closure (range (increment a b)) : Set Plane) := by
  let H := (Subgroup.closure (range (increment a b))).topologicalClosure
  have c : IsClosed (H : Set Plane) := isClosed_closure
  have mem (i : Bit) : increment a b i ∈ H :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (mem_range_self _))
  have v : ((1:T),point b) ∈ H := by
    rw [←line_difference a b]
    exact H.mul_mem (mem 1) (H.inv_mem (mem 0))
  have w : (point a,(1:T)) ∈ H := by simpa [increment] using mem 0
  rintro ⟨x,y⟩
  have axis : (x,(1:T)) ∈ H := by
    have s : IsClosed {z : T | (z,(1:T)) ∈ H} :=
      c.preimage (continuous_id.prodMk continuous_const)
    refine (multiples ha).induction_on (p := fun z => (z,(1:T)) ∈ H) x s ?_
    intro k
    have eq : (point a,(1:T)) ^ k = (point a ^ k,(1:T)) := by
      apply Prod.ext
      · exact map_zpow (MonoidHom.fst T T) (point a,(1:T)) k
      exact (map_zpow (MonoidHom.snd T T) (point a,(1:T)) k).trans (one_zpow k)
    rw [←eq]
    exact H.zpow_mem w _
  change (x,y) ∈ H
  simpa using H.mul_mem axis (line_mem c hb v y)

end Torus

end CutOverlaps.History.Junction.Rotor
end

/-! The uncut past and future each see the central sign. That common half-mass event witnesses failure of hypothesis (T), despite independence after any positive gap. -/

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

open Coin

def lastSign (u : Stream Letter) : Bit := (u 0).2
def firstSign (u : Stream Letter) : Bit := (u 0).1

theorem last_m : Measurable lastSign := (measurable_pi_apply 0).snd
theorem first_m : Measurable firstSign := (measurable_pi_apply 0).fst

theorem last_read (x : Path Bit) : lastSign (past (display x)) = x 0 := by
  change x (-(0:ℤ)-1+1) = x 0
  norm_num

theorem first_read (x : Path Bit) (n : ℕ) :
    firstSign (future (shift n (display x))) = x n := by
  rw [firstSign,future_at]
  simp [shift,display,Sharp.Window.showTape]

def L := lastSign ⁻¹' {0}
def H := firstSign ⁻¹' {0}
def common : Set (Bridge.Ends Letter) := Prod.fst ⁻¹' L

theorem at_mid (x : Path Bit) :
    CommonStates.Process.cut 0 (display x) ∈ common ↔ x 0 = 0 := by
  change lastSign (past (display x)) = 0 ↔ _
  rw [last_read]

theorem common_event : CommonStates.Readout.CommonEvent source.pair common := by
  have ml : MeasurableSet L := last_m (measurableSet_singleton _)
  have mh : MeasurableSet H := first_m (measurableSet_singleton _)
  refine ⟨L,H,ml,mh,EventuallyEq.rfl,?_⟩
  have m := (measurable_fst ml).iff (measurable_snd mh)
  have eq : ∀ᵐ z ∂source.pair, z ∈ common ↔ z ∈ Prod.snd ⁻¹' H := by
    have step : MeasurableSet {z | z ∈ common ↔ z ∈ Prod.snd ⁻¹' H} := m
    rw [Law.pair,←read.map_eq,Measure.map_map (CommonStates.Process.m_cut _) read.measurable,
      ae_map_iff ((CommonStates.Process.m_cut _).comp read.measurable).aemeasurable step]
    filter_upwards with x
    rw [Function.comp_apply,at_mid]
    change _ ↔ firstSign (future (display x)) = 0
    rw [firstSign,future_at]
    rfl
  exact eq.mono (fun _ hx => propext hx)

theorem common_mass : source.pair.real common = 1/2 := by
  have m : MeasurableSet common := measurable_fst (last_m (measurableSet_singleton _))
  have mp := (MeasurePreserving.mk (CommonStates.Process.m_cut 0) (μa := source.μ) rfl).comp read
  have e := mp.measure_preimage m.nullMeasurableSet
  have eq : (CommonStates.Process.cut 0 ∘ display) ⁻¹' common =
      (fun x : Path Bit => x 0) ⁻¹' {0} := Set.ext at_mid
  rw [eq,(site 0).measure_preimage (measurableSet_singleton _).nullMeasurableSet] at e
  exact congrArg ENNReal.toReal e.symm |>.trans (mass 0)

theorem nontrivial : ¬CommonStates.Readout.Trivial source.pair := by
  intro h
  have m := common_mass
  rcases h common common_event with z | z <;>
    rw [measureReal_def,measure_congr z] at m <;> norm_num at m

end Signs

end CutOverlaps.History.Junction.Rotor
end

/-! The subgroup of differences is the vertical circle. It has zero ambient Haar measure, but Haar probability on the subgroup is nonatomic. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Torus

open Coin Multiplicative Examples

variable {a b : ℝ}

def vertical : Subgroup Plane := (MonoidHom.fst T T).ker

theorem vertical_iff (x : Plane) : x ∈ vertical ↔ x.1 = 1 := Iff.rfl

theorem fibre (a : ℝ) (hb : Irrational b) : N (increment a b) = vertical := by
  have small : Subgroup.normalClosure (differences (increment a b)) ≤ vertical := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨⟨i,j⟩,rfl⟩
    rw [SetLike.mem_coe,vertical_iff]
    simp [increment]
  refine le_antisymm ((Subgroup.normalClosure _).topologicalClosure_minimal small
    (isClosed_singleton.preimage continuous_fst)) ?_
  have v : ((1:T),point b) ∈ N (increment a b) :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨(1,0),line_difference a b⟩)
  rintro ⟨x,y⟩ hx
  change x = 1 at hx
  subst x
  exact line_mem (closed _) hb v y

theorem vertical_null (μ : Measure Plane) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    μ (vertical : Set Plane) = 0 := by
  letI := no_atoms T (haarP T)
  have mp : MeasurePreserving (MonoidHom.fst T T) μ (haarP T) :=
    MonoidHom.measurePreserving continuous_fst (fun x => ⟨(x,1),rfl⟩) (by simp)
  exact (mp.measure_preimage (measurableSet_singleton (1:T)).nullMeasurableSet).trans
    (measure_singleton _)

theorem nonatomic (a : ℝ) (hb : Irrational b)
    (ν : Measure (N (increment a b))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    NoAtoms ν := by
  let f : T → N (increment a b) := fun x => ⟨(1,x),by rw [fibre a hb]; exact rfl⟩
  have inj : Function.Injective f := fun _ _ e => congrArg (fun z => z.val.2) e
  letI := Infinite.of_injective f inj
  exact no_atoms _ ν

theorem not_identity (h : Irrational b) : point b ≠ 1 := by
  have d : DenseRange (fun i : ℤ => i • (b : AddCircle (1:ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using h)
  have q := AddCircle.denseRange_zsmul_iff.mp d
  intro e
  have eq : (b : AddCircle (1:ℝ)) = 0 := congrArg toAdd e
  simp [eq] at q

theorem distinct (a : ℝ) (hb : Irrational b) : Function.Injective (increment a b) := by
  intro x y h
  have e := congrArg Prod.snd h
  fin_cases x <;> fin_cases y <;>
    simp [increment,not_identity hb,Ne.symm (not_identity hb)] at e ⊢

theorem uniform (a : ℝ) (hb : Irrational b) (i : Bit) :
    (tape.μ.map (R (increment a b) 1)).real {increment a b i} = 1/2 := by
  have eq : R (increment a b) 1 = increment a b ∘ (fun x : Path Bit => x 0) :=
    funext (fun x => R_one _ _)
  rw [eq,←Measure.map_map (measurable_of_countable _) (site 0).measurable,(site 0).map_eq,
    measureReal_def,Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    ←Set.image_singleton,(distinct a hb).preimage_image]
  exact mass i

end Torus

end CutOverlaps.History.Junction.Rotor
end

/-! Signs are written multiplicatively using the two-element group. Its metric is automatically bi-invariant. All signs occur as rotations and as differences. -/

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

open Coin Multiplicative

abbrev Sign := Multiplicative Bit

scoped instance signMetric : MetricSpace Sign := TopologicalSpace.metrizableSpaceMetric Sign
scoped instance signMeasurable : MeasurableSpace Sign := borel Sign
scoped instance signBorel : BorelSpace Sign := ⟨rfl⟩

theorem sign_isometry (f : Sign → Sign) (hf : Function.Injective f) : Isometry f := by
  have two : ∀ a b c d : Bit, a ≠ b → c ≠ d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    decide
  apply Isometry.of_dist_eq
  intro x y
  by_cases e : x = y
  · simp [e]
  have h : (f x = x ∧ f y = y) ∨ (f x = y ∧ f y = x) :=
    two (f x).toAdd (f y).toAdd x.toAdd y (fun z => e (hf z)) e
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · rw [a,b]
  rw [a,b,dist_comm]

scoped instance signLeft : IsIsometricSMul Sign Sign :=
  ⟨fun x => sign_isometry _ (fun _ _ h => mul_left_cancel (a := x) h)⟩

scoped instance signRight : IsIsometricSMul Signᵐᵒᵖ Sign :=
  ⟨fun x => sign_isometry _ (fun u v h => mul_right_cancel (show u*x.unop = v*x.unop from h))⟩

theorem square (x : Bit) : ofAdd x * ofAdd x = 1 := by
  fin_cases x <;> rfl

def action (v : Letter) : Sign := ofAdd v.1 * ofAdd v.2

theorem onto : Function.Surjective action := by
  intro x
  exact ⟨(x.toAdd,0),by simp [action]⟩

theorem generated : Dense (Subgroup.closure (range action) : Set Sign) := by
  intro x
  exact subset_closure (Subgroup.subset_closure (onto x))

theorem total : N action = ⊤ := by
  apply top_unique
  intro x _
  refine (Subgroup.le_topologicalClosure _)
    (Subgroup.subset_normalClosure (s := differences action) ?_)
  obtain ⟨i,hi⟩ := onto x
  obtain ⟨j,hj⟩ := onto 1
  exact ⟨(i,j),by simp [hi,hj]⟩

theorem telescopes (x : Path Bit) (n : ℕ) :
    R action n (display x) = ofAdd (x 0) * ofAdd (x n) := by
  induction n with
  | zero => simp [square]
  | succ n ih =>
    rw [R_add,ih,R_one]
    change _ * (ofAdd (x (0+n)) * ofAdd (x (0+n+1))) = _
    simp only [zero_add,Nat.cast_add,Nat.cast_one]
    rw [←mul_assoc,mul_assoc _ (ofAdd (x n)) (ofAdd (x n)),square,mul_one]

def readEnds (z : Bridge.Ends Letter) := ofAdd (lastSign z.1) * ofAdd (firstSign z.2)

theorem readEnds_m : Measurable readEnds :=
  (measurable_of_countable action).comp
    ((last_m.comp measurable_fst).prodMk (first_m.comp measurable_snd))

theorem determined (n : ℕ) :
    ∀ᵐ x ∂source.μ, R action n x = readEnds (Bridge.ends n x) := by
  have m : MeasurableSet {x | R action n x = readEnds (Bridge.ends n x)} :=
    measurableSet_eq_fun (R_m action n) (readEnds_m.comp (Bridge.ends_m n))
  rw [←read.map_eq,ae_map_iff read.measurable.aemeasurable m]
  filter_upwards with x
  rw [telescopes]
  change _ = ofAdd (lastSign (past (display x))) * ofAdd (firstSign (future (shift n (display x))))
  rw [last_read,first_read]

end Signs

end CutOverlaps.History.Junction.Rotor
end

/-! All products along a returning sequence of lengths form a countable set. Away from the vertical circle its closure only contains existing points, since every sufficiently late level misses the same neighborhood. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Torus

open Coin Multiplicative Examples

variable {a b : ℝ}

def level (a b : ℝ) (n : ℕ) : Set Plane :=
  range (wordValue (increment a b) : Word Bit n → Plane)

def products (a b : ℝ) (j : ℕ → ℕ) := ⋃ k, level a b (j k)

theorem finite (a b : ℝ) (n : ℕ) : (level a b n).Finite := finite_range _

theorem countable (a b : ℝ) (j : ℕ → ℕ) : (products a b j).Countable :=
  countable_iUnion (fun _ => (finite _ _ _).countable)

theorem contains (a b : ℝ) (j : ℕ → ℕ) (k : ℕ) (x : Path Bit) :
    R (increment a b) (j k) x ∈ products a b j :=
  mem_iUnion.mpr ⟨k,fun i => x i.val,rfl⟩

theorem location (a b : ℝ) {x : Plane} (hx : x ∈ level a b n) : x.1 = point a ^ n := by
  have list (l : List Bit) : (l.map (increment a b)).prod.1 = point a ^ l.length := by
    induction l with
    | nil => simp
    | cons i s ih => simp [increment,ih,pow_succ']
  obtain ⟨w,rfl⟩ := hx
  simpa only [wordValue,List.length_ofFn] using list (List.ofFn w)

theorem closure_upper (b : ℝ) {j : ℕ → ℕ}
    (near : Tendsto (fun k => point a ^ j k) atTop (𝓝 1)) :
    closure (products a b j) ⊆ products a b j ∪ (vertical : Set Plane) := by
  intro x hx
  by_cases hit : x ∈ vertical
  · exact Or.inr hit
  have off : x.1 ≠ 1 := hit
  obtain ⟨D,E,od,oe,xd,one,sep⟩ := t2_separation off
  obtain ⟨m,late⟩ := eventually_atTop.mp (near.eventually (oe.mem_nhds one))
  let F := ⋃ k ∈ Iio m, level a b (j k)
  have f : F.Finite := (finite_Iio m).biUnion (fun _ _ => finite _ _ _)
  have cover : products a b j ⊆ F ∪ (Prod.fst ⁻¹' D)ᶜ := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    by_cases sm : k < m
    · exact Or.inl (mem_iUnion₂.mpr ⟨k,sm,hk⟩)
    right
    intro d
    exact disjoint_left.mp sep d (by rw [location a b hk]; exact late k (not_lt.mp sm))
  have c := closure_minimal cover (f.isClosed.union (od.preimage continuous_fst).isClosed_compl)
  rcases c hx with low | impossible
  · obtain ⟨k,_,h⟩ := mem_iUnion₂.mp low
    exact Or.inl (mem_iUnion.mpr ⟨k,h⟩)
  exact (impossible xd).elim

theorem boundary_null (μ : Measure Plane) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (b : ℝ) {j : ℕ → ℕ} (near : Tendsto (fun k => point a ^ j k) atTop (𝓝 1)) :
    μ (frontier (products a b j)) = 0 := by
  letI := no_atoms Plane μ
  refine measure_mono_null (frontier_subset_closure.trans (closure_upper b near)) ?_
  exact measure_union_null ((countable a b j).measure_zero μ) (vertical_null μ)

theorem coset_null (a : ℝ) (hb : Irrational b) (j : ℕ → ℕ)
    (ν : Measure (N (increment a b))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (i : Bit) (n : ℕ) : phaseLaw (increment a b) i ν n (products a b j) = 0 := by
  letI := nonatomic a hb ν
  rw [phaseLaw,Measure.map_apply (phase_m _ _ _) (countable _ _ _).measurableSet]
  exact ((countable _ _ _).preimage (fun _ _ h => Subtype.ext (mul_left_cancel h))).measure_zero _

end Torus

end CutOverlaps.History.Junction.Rotor
end

/-! Even though the ends recover the intervening rotation, its marginal is exactly Haar at every strictly positive length. The predicted coset law is Haar as well. -/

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

open Coin Multiplicative Examples

theorem sign_mass (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (x : Sign) :
    μ.real {x} = 1/2 := by
  have both : ({1} : Set Sign) ∪ {ofAdd (1:Bit)} = univ := by
    ext y
    obtain ⟨v,rfl⟩ := ofAdd.surjective y
    fin_cases v
    · exact iff_of_true (Or.inl rfl) trivial
    exact iff_of_true (Or.inr rfl) trivial
  have apart : Disjoint ({1} : Set Sign) {ofAdd (1:Bit)} :=
    disjoint_singleton_right.mpr (show ofAdd (1:Bit) ≠ (1:Sign) by decide)
  have eq := measureReal_union (μ := μ) apart (measurableSet_singleton _)
  rw [both,probReal_univ,measureReal_def,measureReal_def,μ.haar_singleton (ofAdd (1:Bit))] at eq
  rw [measureReal_def,μ.haar_singleton]
  linarith only [eq]

theorem uniform (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    MeasurePreserving (ofAdd : Bit → Sign) coin μ := by
  have m := measurable_of_countable (ofAdd : Bit → Sign)
  refine ⟨m,Measure.ext_of_singleton ?_⟩
  intro x
  have e : (ofAdd : Bit → Sign) ⁻¹' {x} = {x.toAdd} := by
    ext y
    exact Iff.rfl
  rw [Measure.map_apply m (measurableSet_singleton _),e]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    ((mass _).trans (sign_mass _ _).symm)

theorem action_law (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    MeasurePreserving action (coin.prod coin) μ := by
  let f := fun x y : Bit => ofAdd x * ofAdd y
  have each (x : Bit) : MeasurePreserving (f x) coin μ :=
    (measurePreserving_mul_left μ (ofAdd x)).comp (uniform μ)
  have product := (MeasurePreserving.id coin).skew_product (g := f)
    (measurable_of_countable _) (ae_of_all _ (fun x => (each x).map_eq))
  exact measurePreserving_snd.comp product

theorem marginal (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] (hn : 0 < n) :
    source.μ.map (R action n) = μ := by
  have eq : (R action n) ∘ display = action ∘ (fun x : Path Bit => (x 0,x n)) :=
    funext (fun x => telescopes x n)
  rw [←read.map_eq,Measure.map_map (R_m _ _) read.measurable,eq]
  exact ((action_law μ).comp (sites hn)).map_eq

theorem predicted (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (ν : Measure (N action)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (a : Letter) (n : ℕ) : phaseLaw action a ν n = μ := by
  have surj : Function.Surjective (N action).subtype := by
    intro g
    exact ⟨⟨g,by rw [total]; trivial⟩,rfl⟩
  have mp : MeasurePreserving (N action).subtype ν μ :=
    MonoidHom.measurePreserving continuous_subtype_val surj (by simp)
  exact ((measurePreserving_mul_left μ _).comp mp).map_eq

theorem decoded_law (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (independent source).map readEnds = μ := by
  have e : source.μ.map (R action 1) = source.μ.map (readEnds ∘ Bridge.ends 1) :=
    Measure.map_congr (determined 1)
  rw [←beta_zero (Nat.succ_pos 0),Measure.map_map readEnds_m (Bridge.ends_m _),←e]
  exact marginal μ (Nat.succ_pos 0)

end Signs

end CutOverlaps.History.Junction.Rotor
end

/-! Select recurrent first coordinates and record the actual and predicted masses of every product set. The discrepancy is exactly one, not just bounded away from zero. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Torus

open Coin Multiplicative Examples

variable {a b : ℝ}

theorem lengths (a : ℝ) (hb : Irrational b) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun k => point a ^ j k) atTop (𝓝 1) ∧
      Tendsto (fun k => angle (increment a b) 0 ^ j k) atTop (𝓝 1) := by
  obtain ⟨j,grow,near⟩ := return_powers (increment a b) 0
  let π := MonoidHom.fst T T
  have ker : N (increment a b) ≤ π.ker := (fibre a hb).le
  let φ := QuotientGroup.lift (N (increment a b)) π ker
  have c : Continuous φ := by
    apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    exact continuous_fst
  refine ⟨j,grow,?_,near⟩
  have eq : φ (angle (increment a b) 0) = point a := rfl
  simpa only [Function.comp_def,map_pow,map_one,eq] using (c.tendsto 1).comp near

theorem actual (a b : ℝ) (j : ℕ → ℕ) (k : ℕ) :
    tape.μ.map (R (increment a b) (j k)) (products a b j) = 1 := by
  rw [Measure.map_apply (R_m _ _) (countable a b j).measurableSet]
  have eq : R (increment a b) (j k) ⁻¹' products a b j = univ :=
    eq_univ_of_forall (contains _ _ _ _)
  rw [eq,measure_univ]

theorem gap (a : ℝ) (hb : Irrational b) (j : ℕ → ℕ)
    (ν : Measure (N (increment a b))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] (k : ℕ) :
    |(∫ x, Bridge.bit (products a b j) (R (increment a b) (j k) x) ∂tape.μ) -
      ∫ r, Bridge.bit (products a b j) r ∂phaseLaw (increment a b) 0 ν (j k)| = 1 := by
  have m := (countable a b j).measurableSet
  have eq (μ : Measure Plane) : (∫ r, Bridge.bit (products a b j) r ∂μ) =
      μ.real (products a b j) := by rw [Bridge.bit,integral_indicator_const _ m,smul_eq_mul,mul_one]
  rw [←integral_map (μ := tape.μ) (R_m (increment a b) (j k)).aemeasurable
      (Bridge.bit_m m).aestronglyMeasurable,eq,eq,measureReal_def,measureReal_def,
      actual,coset_null a hb]
  simp

end Torus

end CutOverlaps.History.Junction.Rotor
end

/-! A fixed continuous rotation test and a fixed end test retain correlation one quarter at every positive gap. This rules out any two-ends convergence of the stated kind. -/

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

open Coin Examples

def plus : Sign → ℝ := Bridge.bit {1}

def forecast := plus ∘ readEnds

theorem plus_c : Continuous plus := continuous_of_discreteTopology

theorem plus_b (g : Sign) : plus g ∈ Icc 0 1 := Bridge.bit_range _ _

theorem plus_mean (μ : Measure Sign) [μ.IsHaarMeasure] [IsProbabilityMeasure μ] :
    (∫ g, plus g ∂μ) = 1/2 := by
  rw [plus,Bridge.bit,integral_indicator_const _ (measurableSet_singleton _),
    smul_eq_mul,mul_one,sign_mass]

theorem forecast_mean : (∫ z, forecast z ∂independent source) = 1/2 := by
  have v := plus_mean (haarP Sign)
  rw [←decoded_law (haarP Sign),
    integral_map readEnds_m.aemeasurable plus_c.measurable.aestronglyMeasurable] at v
  exact v

theorem observed_mean (hn : 0 < n) :
    (∫ x, plus (R action n x) * forecast (Bridge.ends n x) ∂source.μ) = 1/2 := by
  have v := plus_mean (haarP Sign)
  rw [←marginal (haarP Sign) hn,
    integral_map (R_m _ _).aemeasurable plus_c.measurable.aestronglyMeasurable] at v
  refine Eq.trans (integral_congr_ae ?_) v
  filter_upwards [determined n] with x hx
  rw [hx,forecast,Function.comp_apply]
  by_cases e : readEnds (Bridge.ends n x) ∈ ({1} : Set Sign)
  · simp only [plus,Bridge.bit,indicator_of_mem e,mul_one]
  simp only [plus,Bridge.bit,indicator_of_notMem e,mul_zero]

variable (a : Letter) (ν : Measure (N action)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]

theorem gap (hn : 0 < n) :
    |(∫ x, plus (R action n x) * forecast (Bridge.ends n x) ∂source.μ) -
        (∫ r, plus r ∂phaseLaw action a ν n) * ∫ z, forecast z ∂independent source| =
      1/4 := by
  rw [observed_mean hn,forecast_mean,predicted (haarP Sign),plus_mean]
  norm_num

theorem impossible (ρ : ℕ → Bridge.Ends Letter → Measure Sign)
    (e : ℕ → Bridge.Ends Letter → ℝ) : ¬TwoEnds source action a ν ρ e := by
  intro h
  obtain ⟨n,small,pos⟩ := (((h.small plus_c).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num))).and (eventually_gt_atTop 0)).exists
  have bound := h.single n plus_c.measurable plus_b (F := forecast)
    (plus_c.measurable.comp readEnds_m) (fun z => plus_b _)
  rw [gap a ν pos] at bound
  exact small.not_ge bound

theorem result :
    Bridge.AllLetters source ∧ source.pair ≤ (2:ℝ≥0∞) • independent source ∧
    ¬CommonStates.Readout.Trivial source.pair ∧ N action = ⊤ ∧
    Dense (Subgroup.closure (range action) : Set Sign) ∧
    ∀ n : ℕ, 0 < n →
      source.μ.map (Bridge.ends n) = independent source ∧
      source.μ.map (R action n) = haarP Sign ∧
      (∀ᵐ x ∂source.μ, R action n x = readEnds (Bridge.ends n x)) :=
  ⟨full,cut_domination,nontrivial,total,generated,
    fun n hn => ⟨beta_zero hn,marginal _ hn,determined n⟩⟩

end Signs

end CutOverlaps.History.Junction.Rotor
end

/-! Every vertical point is a limit of products along the returning lengths. The boundary thus has full probability on the limiting coset, notwithstanding its zero ambient Haar measure. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Torus

open Coin Multiplicative Examples

variable {a b : ℝ}

theorem word_level (a b : ℝ) (l : List Bit) :
    (l.map (increment a b)).prod ∈ level a b l.length :=
  ⟨l.get,by rw [wordValue,List.ofFn_get]⟩

theorem fixed_height (a b : ℝ) (h : m ≤ n) :
    (point a ^ n,point b ^ m) ∈ level a b n := by
  have v := word_level a b (List.replicate (n-m) 0 ++ List.replicate m 1)
  rw [List.length_append,List.length_replicate,List.length_replicate,Nat.sub_add_cancel h,
    List.map_append,List.map_replicate,List.map_replicate,List.prod_append,
    List.prod_replicate,List.prod_replicate] at v
  have eq : increment a b 0 ^ (n-m) * increment a b 1 ^ m = (point a ^ n,point b ^ m) := by
    apply Prod.ext
    · change MonoidHom.fst T T (_ * _) = point a ^ n
      rw [map_mul,map_pow,map_pow]
      change point a ^ (n-m) * point a ^ m = point a ^ n
      rw [←pow_add,Nat.sub_add_cancel h]
    change MonoidHom.snd T T (_ * _) = point b ^ m
    rw [map_mul,map_pow,map_pow]
    change (1:T) ^ (n-m) * point b ^ m = point b ^ m
    rw [one_pow,one_mul]
  exact eq ▸ v

theorem closure_lower (hb : Irrational b) {j : ℕ → ℕ}
    (grow : Tendsto j atTop atTop) (near : Tendsto (fun k => point a ^ j k) atTop (𝓝 1)) :
    (vertical : Set Plane) ⊆ closure (products a b j) := by
  rintro ⟨x,y⟩ hx
  change x = 1 at hx
  subst x
  have hd : DenseRange (fun m : ℕ => point b ^ m) := denseRange_zpow_iff_pow.mp (multiples hb)
  have s : IsClosed {z : T | ((1:T),z) ∈ closure (products a b j)} :=
    isClosed_closure.preimage (continuous_const.prodMk continuous_id)
  refine hd.induction_on (p := fun z => ((1:T),z) ∈ closure (products a b j)) y s ?_
  intro m
  refine mem_closure_of_tendsto (near.prodMk_nhds (tendsto_const_nhds (x := point b ^ m))) ?_
  filter_upwards [grow.eventually (eventually_ge_atTop m)] with k hk
  exact mem_iUnion.mpr ⟨k,fixed_height a b hk⟩

theorem limiting_boundary (hb : Irrational b) {j : ℕ → ℕ}
    (grow : Tendsto j atTop atTop) (near : Tendsto (fun k => point a ^ j k) atTop (𝓝 1))
    (ν : Measure (N (increment a b))) [ν.IsHaarMeasure] [IsProbabilityMeasure ν] :
    cosetLaw (increment a b) ν 1 (frontier (products a b j)) = 1 := by
  let μ := phaseLaw (increment a b) 0 ν 0
  have eq : cosetLaw (increment a b) ν 1 = μ := by
    simpa only [pow_zero] using coset_power (increment a b) 0 ν 0
  have onLine : ∀ᵐ x ∂μ, x ∈ vertical := by
    refine (ae_map_iff (phase_m _ _ _).aemeasurable
      (isClosed_singleton.preimage continuous_fst).measurableSet).mpr ?_
    filter_upwards with x
    rw [pow_zero,one_mul]
    exact (fibre a hb).le x.property
  have outside : ∀ᵐ x ∂μ, x ∉ products a b j := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using coset_null a hb j ν 0 0
  rw [eq]
  refine (ae_iff_prob_eq_one (p := fun x => x ∈ frontier (products a b j))
    (measurableSet_setOf.mp measurableSet_frontier)).mp ?_
  filter_upwards [onLine,outside] with x hx hy
  rw [frontier_eq_closure_inter_closure]
  exact ⟨closure_lower hb grow near hx,subset_closure hy⟩

end Torus

end CutOverlaps.History.Junction.Rotor
end

/-! Counterexamples at the end of §2.7. The sign process is in Signs.result, Signs.gap and Signs.impossible. The torus example below also identifies the exact closure and both boundary probabilities. -/

noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction.Rotor

variable {A K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
variable [MeasurableSpace A] [MeasurableSpace K] [BorelSpace K]
variable {p : Law A} {U : A → K} {a : A} {ν : Measure (N U)}
variable {ρ : ℕ → Bridge.Ends A → Measure K} {e : ℕ → Bridge.Ends A → ℝ}
variable {n m j k : ℕ}

namespace Torus

open Coin Multiplicative Examples

variable {a b : ℝ}

omit [MeasurableSpace A] in
theorem fibre_probability (U : A → K) [CompactSpace K] :
    ∃ ν : Measure (N U), ν.IsHaarMeasure ∧ IsProbabilityMeasure ν := by
  letI : CompactSpace (N U) := isCompact_iff_compactSpace.mp (closed U).isCompact
  exact ⟨haarP _,inferInstance,inferInstance⟩

theorem result (ha : Irrational a) (hb : Irrational b) :
    Bridge.AllLetters tape ∧ CommonStates.Readout.Trivial tape.pair ∧
    tape.pair = independent tape ∧ Dense (Subgroup.closure (range (increment a b)) : Set Plane) ∧
    N (increment a b) = vertical ∧
    (∀ i, (tape.μ.map (R (increment a b) 1)).real {increment a b i} = 1/2) ∧
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ Tendsto (fun k => point a ^ j k) atTop (𝓝 1) ∧
      Tendsto (fun k => angle (increment a b) 0 ^ j k) atTop (𝓝 1) ∧
      (products a b j).Countable ∧
      closure (products a b j) = products a b j ∪ (vertical : Set Plane) ∧
      haarP Plane (frontier (products a b j)) = 0 ∧
      (∀ k, tape.μ.map (R (increment a b) (j k)) (products a b j) = 1) ∧
      ∀ ν : Measure (N (increment a b)), ν.IsHaarMeasure → IsProbabilityMeasure ν →
        cosetLaw (increment a b) ν 1 (frontier (products a b j)) = 1 ∧
        (∀ k, phaseLaw (increment a b) 0 ν (j k) (products a b j) = 0) ∧
        ∀ φ : Plane → ℝ, Continuous φ →
          Tendsto (fun k => ∫ r, φ r ∂phaseLaw (increment a b) 0 ν (j k)) atTop
            (𝓝 (∫ r, φ r ∂cosetLaw (increment a b) ν 1)) := by
  obtain ⟨j,grow,near,phase⟩ := lengths a hb
  refine ⟨Coin.full,Coin.trivial,Coin.split,generated ha hb,fibre a hb,uniform a hb,
    j,grow,near,phase,countable _ _ _,?_,boundary_null _ _ near,actual _ _ _,?_⟩
  · exact Subset.antisymm (closure_upper b near)
      (union_subset subset_closure (closure_lower hb grow near))
  intro ν hν pν
  exact ⟨limiting_boundary hb grow near ν,fun k => coset_null a hb j ν _ _,
    fun _ c => phase_weak ν phase c⟩

end Torus

end CutOverlaps.History.Junction.Rotor
end
