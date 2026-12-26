import CutOverlaps.JunctionMapRate
import CutOverlaps.JunctionPacking
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! Integrating sections of events under independent draws. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

variable {μ ν : Measure X} {ξ : Measure Y}

def row (U : Set (X × Y)) (x : X) := Prod.mk x ⁻¹' U

theorem section_cost [IsFiniteMeasure μ] [IsFiniteMeasure ξ]
    {U : Set (X × Y)} (mu : MeasurableSet U) :
    (μ.prod ξ).real U = ∫ x, ξ.real (row U x) ∂μ := by
  have i : Integrable (bit U) (μ.prod ξ) := unit_int (bit_m mu) (bit_abs U)
  have eq (x : X) : (∫ y, bit U (x,y) ∂ξ) = ξ.real (row U x) := by
    rw [show (fun y => bit U (x,y)) = bit (Prod.mk x ⁻¹' U) from funext (bit_comp U (Prod.mk x))]
    unfold bit row
    rw [integral_indicator (measurable_prodMk_left mu)]
    simp
  have t := integral_prod _ i
  simp_rw [eq] at t
  rw [←t,bit,integral_indicator mu]
  simp

theorem row_m [SFinite ξ] {U : Set (X × Y)} (mu : MeasurableSet U) :
    Measurable fun x => ξ.real (row U x) :=
  (measurable_measure_prodMk_left (ν:=ξ) mu).ennreal_toReal

theorem row_i [IsFiniteMeasure μ] [IsProbabilityMeasure ξ]
    {U : Set (X × Y)} (mu : MeasurableSet U) :
    Integrable (fun x => ξ.real (row U x)) μ := by
  apply unit_int (row_m mu)
  intro x
  rw [abs_of_nonneg measureReal_nonneg]
  simpa using measureReal_mono (μ:=ξ) (subset_univ (row U x))

def Excess (μ ν : Measure X) (ε : ℝ) :=
  ∀ U : Set X, MeasurableSet U → μ.real U ≤ ν.real U + ε

theorem Excess.trans {η : Measure X} (a : Excess μ ν ε) (b : Excess ν η δ) :
    Excess μ η (ε+δ) := by
  intro U m
  linarith only [a U m,b U m]

theorem Excess.prod [IsProbabilityMeasure μ] {η : Measure Y}
    [IsProbabilityMeasure ξ] [IsProbabilityMeasure η] (e : Excess ξ η ε) :
    Excess (μ.prod ξ) (μ.prod η) ε := by
  intro U m
  rw [section_cost m,section_cost m]
  have t := integral_mono (row_i (μ:=μ) (ξ:=ξ) m)
    ((row_i (ξ:=η) m).add (integrable_const ε)) fun x => e _ (measurable_prodMk_left m)
  simp only [Pi.add_apply] at t
  rw [integral_add (row_i m) (integrable_const _)] at t
  simpa using t

end CutOverlaps.History.Junction.Collect
end

/-! Lifting subprobabilities through an observation without disintegrating paths. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

variable {μ ν : Measure X} {ξ : Measure Y}

theorem pull [IsFiniteMeasure μ] [IsFiniteMeasure ξ] {F : X → Y} (mf : Measurable F)
    (le : ξ ≤ μ.map F) :
    ∃ η : Measure X, η ≤ μ ∧ η.map F = ξ := by
  let Q := μ.map F
  let r := ξ.rnDeriv Q
  have mr : Measurable r := ξ.measurable_rnDeriv _
  letI : IsFiniteMeasure Q := inferInstanceAs (IsFiniteMeasure (μ.map F))
  refine ⟨μ.withDensity (r ∘ F),?_,?_⟩
  · have one : r ≤ᵐ[Q] 1 := Measure.rnDeriv_le_one_of_le le
    have hi : r ∘ F ≤ᵐ[μ] 1 := ae_of_ae_map mf.aemeasurable one
    exact (withDensity_mono hi).trans_eq (by simp)
  have e : (μ.withDensity (r ∘ F)).map F = Q.withDensity r := by
    apply Measure.ext
    intro U m
    rw [Measure.map_apply mf m,withDensity_apply _ (mf m),withDensity_apply _ m,
      show Q = μ.map F from rfl,setLIntegral_map m mr mf]
    rfl
  exact e.trans (ξ.withDensity_rnDeriv_eq Q (Measure.absolutelyContinuous_of_le le))

theorem common [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (h : Excess μ ν ε) :
    ∃ η : Measure X, η ≤ μ ∧ η ≤ ν ∧ 1-ε ≤ η.real univ := by
  obtain ⟨D,m,a,b⟩ := hahn_decomposition ν μ
  let η := μ.restrict D + ν.restrict Dᶜ
  refine ⟨η,Measure.le_iff.mpr ?_,Measure.le_iff.mpr ?_,?_⟩
  · intro S ms
    rw [Measure.add_apply,Measure.restrict_apply ms,Measure.restrict_apply ms]
    exact (add_le_add le_rfl (b _ (ms.inter m.compl) inter_subset_right)).trans_eq
      (measure_inter_add_diff S m)
  · intro S ms
    rw [Measure.add_apply,Measure.restrict_apply ms,Measure.restrict_apply ms]
    exact (add_le_add (a _ (ms.inter m) inter_subset_right) le_rfl).trans_eq
      (measure_inter_add_diff S m)
  rw [Measure.real,Measure.add_apply,Measure.restrict_apply_univ,Measure.restrict_apply_univ,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  change _ ≤ μ.real D + ν.real Dᶜ
  have lo := h _ m.compl
  rw [measureReal_compl m,probReal_univ] at lo
  linarith only [lo]

end CutOverlaps.History.Junction.Collect
end

/-! Reading any initial word jointly with a causal observation after a gap. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

def step (n b : ℕ) (F : Path A → X) (x : Path A) :=
  (block 0 n x,F (shift (↑(n+b)) x))

theorem step_m {F : Path A → X} (mf : Measurable F) (n b : ℕ) :
    Measurable (step n b F) :=
  (measurable_block _ _).prodMk (mf.comp (measurable_shift _))

omit [MeasurableSpace A] [MeasurableSpace X] in
theorem causal_step {F : Path A → X} (hf : Causal F) (n b : ℕ) : Causal (step n b F) := by
  intro x y eq
  apply Prod.ext
  · funext i
    simpa [step,block] using congrFun eq i
  apply hf
  funext i
  simpa [shift,add_comm,add_left_comm,add_assoc] using congrFun eq (i+(n+b))

def read (n : ℕ) (F : Path A → X) (z : Bridge.Ends A) :=
  (block 0 n (shift (-(n:ℤ)) (leftPad z.1)),F (rightPad z.2))

theorem read_m {F : Path A → X} (mf : Measurable F) (n : ℕ) : Measurable (read n F) :=
  ((measurable_block _ _).comp ((measurable_shift _).comp
    (leftPad_m.comp measurable_fst))).prodMk (mf.comp (rightPad_m.comp measurable_snd))

omit [MeasurableSpace A] [MeasurableSpace X] in
theorem read_pair {F : Path A → X} (hf : Causal F) (n : ℕ) (x y : Path A) :
    read n F (past x,future y) = (block 0 n (shift (-(n:ℤ)) x),F y) := by
  apply Prod.ext
  · funext i
    simp only [read,block,shift]
    apply leftPad_past
    omega
  apply hf
  funext i
  rw [future_at,future_at]
  exact rightPad_future y _ (by omega)

omit [MeasurableSpace A] [MeasurableSpace X] in
theorem read_true {F : Path A → X} (hf : Causal F) (n b : ℕ) (x : Path A) :
    read n F (Bridge.ends b (shift n x)) = step n b F x := by
  rw [Bridge.ends, read_pair hf]
  have eq := congrFun (shift_add n (-(n:ℤ)) (A := A)) x
  simp only [add_neg_cancel,shift_zero,id_eq,Function.comp_apply] at eq
  rw [←eq,step,Nat.cast_add,shift_add]
  rfl

end CutOverlaps.History.Junction.Collect
end

/-! Matching a dominated auxiliary law to a large part of the real sample. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

variable {α β μ : Measure X} {ξ η ν : Measure Y}

theorem prod_right [SFinite ξ] [SFinite η] (le : ξ ≤ η) (μ : Measure X) :
    μ.prod ξ ≤ μ.prod η := by
  refine Measure.le_iff.mpr fun U m => ?_
  rw [Measure.prod_apply m,Measure.prod_apply m]
  exact lintegral_mono (fun _ => le _)

theorem prod_left (le : α ≤ β) (ν : Measure Y) [SFinite ν] :
    α.prod ν ≤ β.prod ν := by
  refine Measure.le_iff.mpr fun U m => ?_
  rw [Measure.prod_apply m,Measure.prod_apply m]
  exact lintegral_mono' le le_rfl

theorem real_le [IsFiniteMeasure β] (le : α ≤ β) (S : Set X) :
    α.real S ≤ β.real S := ENNReal.toReal_mono (measure_ne_top _ _) (le S)

theorem scaled [IsFiniteMeasure β] (le : α ≤ (16:ℝ≥0∞) • β) (S : Set X) :
    α.real S ≤ 16 * β.real S := by
  letI : IsFiniteMeasure ((16:ℝ≥0∞) • β) := ⟨by simp; finiteness⟩
  simpa only [measureReal_ennreal_smul_apply,ENNReal.toReal_ofNat] using real_le le S

theorem part {F : X → Y} (mf : Measurable F)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
    (fit : Excess ξ (μ.map F) ε) (dom : ν ≤ (16:ℝ≥0∞) • ξ) :
    ∃ ρ : Measure X, ρ ≤ (16:ℝ≥0∞) • μ ∧ ρ.map F ≤ ν ∧
      1 - 16*ε ≤ ρ.real univ := by
  letI : IsFiniteMeasure ((16:ℝ≥0∞) • μ) := ⟨by simp⟩
  have e : Excess ν (((16:ℝ≥0∞) • μ).map F) (16*ε) := by
    intro U m
    rw [Measure.map_smul,measureReal_ennreal_smul_apply,ENNReal.toReal_ofNat]
    linarith only [scaled dom U,fit U m]
  obtain ⟨η,le,dom',mass⟩ := common e
  letI := isFiniteMeasure_of_le _ le
  obtain ⟨ρ,orig,eq⟩ := pull mf dom'
  rw [←eq,map_measureReal_apply mf MeasurableSet.univ,preimage_univ] at mass
  exact ⟨ρ,orig,eq.trans_le le,mass⟩

end CutOverlaps.History.Junction.Collect
end

/-! A separation estimate uniform in the word length and the observed tail. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

def Gap (p : Law A) (b : ℕ) (ε : ℝ) :=
  ∀ S : Set (Bridge.Ends A), MeasurableSet S →
    |p.μ.real (Bridge.ends b ⁻¹' S) - (p.μ.prod p.μ).real (Bridge.split ⁻¹' S)| ≤ ε

theorem read_product {F : Path A → X} (mf : Measurable F) (hf : Causal F) (n : ℕ) :
    (p.μ.prod p.μ).map (read n F ∘ Bridge.split) =
      (Layer.source p n).prod (p.μ.map F) := by
  have eq : read n F ∘ Bridge.split =
      Prod.map (block 0 n ∘ shift (-(n:ℤ))) F := funext fun z => read_pair hf n z.1 z.2
  rw [eq,←Measure.map_prod_map p.μ p.μ ((measurable_block _ _).comp
    (measurable_shift _)) mf,← Measure.map_map (measurable_block _ _) (measurable_shift _),
    (p.moves_back n).map_eq]
  rfl

theorem split_off (gap : Gap p b ε) {F : Path A → X} (mf : Measurable F) (hf : Causal F)
    (n : ℕ) :
    Excess ((Layer.source p n).prod (p.μ.map F)) (p.μ.map (step n b F)) ε := by
  intro U m
  have mr := read_m mf n
  have r : p.μ.real (Bridge.ends b ⁻¹' (read n F ⁻¹' U)) =
      (p.μ.map (step n b F)).real U := by
    rw [measureReal_def,←(p.moves n).measure_preimage ((ends_m b (mr m)).nullMeasurableSet),
      map_measureReal_apply (step_m mf n b) m,measureReal_def]
    congr 2
    ext x
    simp only [mem_preimage,read_true hf]
  rw [←read_product mf hf n,map_measureReal_apply (mr.comp split_m) m,preimage_comp,←r]
  have h := (abs_le.mp (gap _ (mr m))).1
  linarith only [h]

theorem extend (gap : Gap p b ε) {F : Path A → X} (mf : Measurable F) (hf : Causal F)
    {ν : Measure X} [IsProbabilityMeasure ν] (e : Excess ν (p.μ.map F) δ) (n : ℕ) :
    Excess ((Layer.source p n).prod ν) (p.μ.map (step n b F)) (δ+ε) := by
  letI := Measure.isProbabilityMeasure_map (μ:=p.μ) mf.aemeasurable
  exact e.prod.trans (split_off gap mf hf n)

end CutOverlaps.History.Junction.Collect
end

/-! Discard all rows which lost half of their mass. This doubles the error at most. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

variable [MeasurableSingletonClass X]

theorem atoms (μ : Measure X) [IsFiniteMeasure μ] (T : Finset X) :
    μ.real (T : Set X) = ∑ x ∈ T, μ.real {x} := by
  have pair : Pairwise (fun x y : X => Disjoint ({x}:Set X) {y}) :=
    fun _ _ h => disjoint_singleton.mpr h
  have eq : (T : Set X) = ⋃ x ∈ T, ({x} : Set X) := by ext; simp
  rw [eq,measureReal_biUnion_finset (pair.set_pairwise _) (fun _ _ => measurableSet_singleton _)]

theorem keep {μ ν : Measure X} [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (dom : μ ≤ ν) {G : Set X} (fin : G.Finite) (mass : 1 - ε ≤ μ.real G) :
    ∃ F : Set X, F ⊆ G ∧ 1 - 2*ε ≤ μ.real F ∧ ∀ x ∈ F, ν.real {x} ≤ 2*μ.real {x} := by
  let P (x : X) := ν.real {x} ≤ 2*μ.real {x}
  let T := fin.toFinset
  let F := T.filter P
  refine ⟨F,fun x h => fin.mem_toFinset.mp (Finset.mem_filter.mp h).1,?_,
    fun x h => (Finset.mem_filter.mp h).2⟩
  have total : 2 * μ.real T ≤ ν.real T + μ.real F := by
    rw [atoms,atoms,atoms,Finset.mul_sum,show F = T.filter P from rfl,
      Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    by_cases h : P x
    · rw [if_pos h]
      linarith only [real_le dom {x}]
    rw [if_neg h,add_zero]
    exact (lt_of_not_ge h).le
  have one : ν.real T ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  rw [show (↑T : Set X) = G from fin.coe_toFinset] at total one
  linarith only [one,mass,total]

end CutOverlaps.History.Junction.Collect
end

/-! Normalize once, before any word or testing scale is chosen. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}

variable {μ ρ ξ : Measure X} [IsFiniteMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ξ]
    {P : ℝ}

theorem scale (lo : 1/2 ≤ ρ.real univ) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ENNReal.ofReal (ρ.real univ) • μ = ρ := by
  have h : ρ univ ≠ 0 := by
    intro e
    norm_num [Measure.real,e] at lo
  have t := measure_ne_top ρ univ
  refine ⟨(ρ univ)⁻¹ • ρ,⟨?_⟩,?_⟩
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel h t]
  rw [Measure.real,ENNReal.ofReal_toReal t,smul_smul,ENNReal.mul_inv_cancel h t,one_smul]

omit [IsFiniteMeasure ρ] [IsProbabilityMeasure μ] in
theorem scale_real (pos : 0 ≤ P) (eq : ENNReal.ofReal P • μ = ρ) (U : Set X) :
    ρ.real U = P * μ.real U := by
  rw [←eq,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal pos]

omit [IsFiniteMeasure ρ] in
theorem scale_dom (lo : 1/2 ≤ P) (eq : ENNReal.ofReal P • μ = ρ)
    (le : ρ ≤ (16:ℝ≥0∞) • ξ) : μ ≤ (128:ℝ≥0∞) • ξ := by
  refine Measure.le_iff.mpr fun U _ => ?_
  rw [Measure.smul_apply,smul_eq_mul]
  have hi := scaled le U
  rw [scale_real (by linarith only [lo]) eq] at hi
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  change μ.real U ≤ 128 * ξ.real U
  linarith only [hi,mul_le_mul_of_nonneg_right lo (measureReal_nonneg (μ:=μ) (s:=U)),
    measureReal_nonneg (μ:=ξ) (s:=U)]

omit [IsFiniteMeasure ρ] [IsProbabilityMeasure μ] in
theorem scale_ae {Y : Type*} {f g : X → Y} (pos : 0 < P) (eq : ENNReal.ofReal P • μ = ρ)
    (h : f =ᵐ[ρ] g) : f =ᵐ[μ] g := by
  rw [←eq] at h
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr pos).ne').mp h

end CutOverlaps.History.Junction.Collect
end

/-! The four observations used to sample an actual path. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {S : Similarities A E}
open Layer

abbrev Pair (A E : Type*) (g : ℕ) := Word A g × Word A g × E
abbrev Data (A E : Type*) (n g : ℕ) := Word A n × Pair A E g

def data (S : Similarities A E) (n b g : ℕ) : Path A → Data A E n g :=
  step n b (step g b (step g b S.Y))

theorem data_m (S : Similarities A E) (n b g : ℕ) : Measurable (data S n b g) :=
  step_m (step_m (step_m S.measurable _ _) _ _) _ _

def trial (p : Law A) (S : Similarities A E) (ν : Measure (Word A g)) :=
  (source p g).prod (ν.prod (S.measure p))

instance trial_prob (p : Law A) (S : Similarities A E)
    (ν : Measure (Word A g)) [IsProbabilityMeasure ν] : IsProbabilityMeasure (trial p S ν) :=
  inferInstanceAs (IsProbabilityMeasure ((source p g).prod (ν.prod (S.measure p))))

theorem four (gap : Gap p b ε) (S : Similarities A E) (n g : ℕ) :
    Excess ((source p n).prod (trial p S (source p g))) (p.μ.map (data S n b g)) (3*ε) := by
  rw [show 3*ε = ε+ε+ε by ring]
  letI := Measure.isProbabilityMeasure_map (μ:=p.μ) S.measurable.aemeasurable
  exact extend gap (step_m (step_m S.measurable g b) g b)
    (causal_step (causal_step S.causal g b) g b)
    (extend gap (step_m S.measurable g b) (causal_step S.causal g b)
      (split_off gap S.measurable S.causal g) g) n

end CutOverlaps.History.Junction.Collect
end

/-! One subprobability on real paths for all later tests. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Collect
open Bridge
variable {A X Y : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace Y]
    {p : Law A} {ε δ : ℝ} {n b g : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {S : Similarities A E}
open Layer

structure Raw (p : Law A) (S : Similarities A E) (n b : ℕ)
    (ν : Measure (Word A g)) (ε : ℝ) (ρ : Measure (Path A)) : Prop where
  orig : ρ ≤ (16:ℝ≥0∞) • p.μ
  aux : ρ.map (data S n b g) ≤ (source p n).prod (trial p S ν)
  high : 1-48*ε ≤ ρ.real univ

theorem raw (gap : Gap p b ε) {ν : Measure (Word A g)} [IsProbabilityMeasure ν]
    (dom : ν ≤ (16:ℝ≥0∞) • source p g) (S : Similarities A E) (n : ℕ) :
    ∃ ρ, IsFiniteMeasure ρ ∧ Raw p S n b ν ε ρ := by
  letI : IsFiniteMeasure ((16:ℝ≥0∞) • source p g) := ⟨by simp⟩
  have r := prod_left dom (S.measure p)
  rw [Measure.prod_smul_left] at r
  have s := prod_right r (source p g)
  rw [Measure.prod_smul_right] at s
  have t := prod_right s (source p n)
  rw [Measure.prod_smul_right] at t
  obtain ⟨ρ,orig,aux,high⟩ := part (ν:=(source p n).prod (trial p S ν))
    (data_m S n b g) (four gap S n g) t
  letI : IsFiniteMeasure ((16:ℝ≥0∞) • p.μ) := ⟨by simp⟩
  exact ⟨ρ,isFiniteMeasure_of_le _ orig,orig,aux,by linarith only [high]⟩

theorem Raw.marginal {ν : Measure (Word A g)} [IsProbabilityMeasure ν]
    {ρ : Measure (Path A)} (r : Raw p S n b ν ε ρ) :
    ρ.map (block 0 n) ≤ source p n := by
  have t := Measure.map_mono r.aux measurable_fst
  rw [Measure.map_map measurable_fst (data_m S n b g)] at t
  change ρ.map (block 0 n) ≤ ((source p n).prod (trial p S ν)).fst at t
  simpa only [Measure.fst_prod,measure_univ,one_smul] using t

end CutOverlaps.History.Junction.Collect
end
