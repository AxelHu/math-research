import CutOverlaps.AtlasTranslation
import CutOverlaps.GridPoint
import CutOverlaps.HistoryRates
import CutOverlaps.PhaseReports
import CutOverlaps.SharedReading
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Average

/-! The translation is a vector. Only the two end scales of the trace depend on it. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

def add (g : Coding A I) (u : I → ℝ) : Coding A I where
  value x i := g.value x i + u i
  measurable i := (g.measurable i).add_const _
  bound := g.bound + ∑ i, |u i|
  bounded x i := (abs_add_le _ _).trans
    (add_le_add (g.bounded x i)
      (Finset.single_le_sum (f := fun i => |u i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  future x y h := by rw [g.future x y h]

theorem within (u : I → ℝ) {r : ℝ} :
    (add g u).within x y r ↔ g.within x y r := by
  simp only [Coding.within,add,add_sub_add_right_eq_sub]

def shifted (s : Presentation f I) (u : I → ℝ) : Presentation f I where
  coding := add s.coding u
  point := s.point
  step := s.step
  upper x y i := by simpa only [add,add_sub_add_right_eq_sub] using s.upper x y i
  lower x y r hr near := s.lower x y r hr ((within u).mp near)

def scales (g : Coding A I) (u : I → ℝ) := (add g u).scales 0

theorem label (u : I → ℝ) (j : ℕ) (x y : Path A) :
    y ∈ ((scales g u).atLevel j).atPoint x ↔
      ∀ i, digit j (u i) (g.value y i) = digit j (u i) (g.value x i) := by
  change _ ∈ ((add g u).cell 0 j).atPoint _ ↔ _
  simp only [Coding.cell_iff,digit,add,add_zero]

theorem diameter (u : I → ℝ) (j : ℕ) (h : y ∈ ((scales s.coding u).atLevel j).atPoint x) :
    dist (s.point x) (s.point y) ≤ 2*period j := by
  apply s.lower x y _ (period_pos _).le
  exact fun i => Phase.close (((label u j x y).mp h i).symm)

end CutOverlaps.History.Cube
end

/-! A uniform translation on the full independent product of half-open unit intervals. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

open CutOverlaps.History.Sets.Scan.Sampled (axis stripAt strip_small strip_measurable)

def uniform (I : Type*) [Fintype I] : Measure (I → ℝ) :=
  Measure.pi fun _ : I => axis

theorem uniform_eq (I : Type*) [Fintype I] :
    uniform I = Measure.pi (fun _ : I => volume.restrict (Ico (0:ℝ) 1)) := by
  simp only [uniform,axis,Measure.restrict_congr_set Ico_ae_eq_Icc]

instance uniform_prob (I : Type*) [Fintype I] : IsProbabilityMeasure (uniform I) := by
  unfold uniform
  infer_instance

theorem component (i : I) : MeasurePreserving (fun u : I → ℝ => u i) (uniform I) axis :=
  measurePreserving_eval (fun _ : I => axis) i

def crossing (j : ℕ) (t : I → ℝ) := ⋃ i, (fun u : I → ℝ => u i) ⁻¹' stripAt j (t i)

theorem crossing_small (hj : 4 ≤ j) (t : I → ℝ) :
    (uniform I).real (crossing j t) ≤ Fintype.card I/(j:ℝ) := by
  refine (measureReal_iUnion_fintype_le (μ:=uniform I)
    (fun i => (fun u : I → ℝ => u i) ⁻¹' stripAt j (t i))).trans ?_
  have each (i : I) :
      (uniform I).real ((fun u : I → ℝ => u i) ⁻¹' stripAt j (t i)) ≤ 1/(j:ℝ) :=
    ((component i).measureReal_preimage (strip_measurable j (t i)).nullMeasurableSet).trans_le
      (strip_small hj _)
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => each i)).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring)

def boundary (g : Coding A I) (j : ℕ) : Set ((I → ℝ) × Path A) :=
  {u | u.2 ∈ edge (add g u.1).value j 0 (radius j)}

def edgeLoss (g : Coding A I) (p : Process A) (j : ℕ) (u : I → ℝ) :=
  p.law.real (edge (add g u).value j 0 (radius j))

theorem measurable_boundary (g : Coding A I) (j : ℕ) : MeasurableSet (boundary g j) := by
  let h := fun (i : I) (u : (I → ℝ) × Path A) => g.value u.2 i + u.1 i
  have eq : boundary g j = ⋃ i, Phase.strip (h i) j 0 (radius j) := by
    ext u
    simp only [boundary,edge,mem_setOf_eq,mem_iUnion,add,h,Phase.strip]
  rw [eq]
  refine MeasurableSet.iUnion fun i => Phase.measurable_strip ?_ _ _ _
  exact ((g.measurable i).comp measurable_snd).add
    ((component i).measurable.comp measurable_fst)

theorem loss_integrable (g : Coding A I) (p : Process A) (j : ℕ) :
    Integrable (edgeLoss g p j) (uniform I) := by
  have m : Measurable (edgeLoss g p j) :=
    (measurable_measure_prodMk_left (ν:=p.law) (measurable_boundary g j)).ennreal_toReal
  refine (integrable_const 1).mono' m.aestronglyMeasurable ?_
  filter_upwards with u
  unfold edgeLoss
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

theorem loss_bound (g : Coding A I) (p : Process A) (hj : 4 ≤ j) :
    (∫ u, edgeLoss g p j u ∂uniform I) ≤ Fintype.card I/(j:ℝ) := by
  let S := boundary g j
  let h := S.indicator (fun _ => (1:ℝ))
  have ms := measurable_boundary g j
  have mh : Integrable h ((uniform I).prod p.law) := (integrable_const _).indicator ms
  have left (u) : (∫ x, h (u,x) ∂p.law) = edgeLoss g p j u := by
    exact integral_indicator_one (ms.preimage (measurable_const.prodMk measurable_id))
  have right (x) : (∫ u, h (u,x) ∂uniform I) ≤ Fintype.card I/(j:ℝ) := by
    have eq : (fun u => h (u,x)) =
        (crossing j (g.value x)).indicator (fun _ => (1:ℝ)) := by
      funext u
      simp only [h,Set.indicator,S,boundary,mem_setOf_eq,edge,add,
        Phase.strip,mem_iUnion,crossing,mem_preimage,stripAt,Phase.near,add_zero]
      split_ifs <;> rfl
    have measurable : MeasurableSet (crossing j (g.value x)) :=
      MeasurableSet.iUnion fun i => (component i).measurable (strip_measurable j _)
    rw [eq]
    exact (integral_indicator_one (μ:=uniform I) measurable).trans_le (crossing_small hj _)
  simp_rw [←left]
  rw [←integral_prod h mh,integral_prod_symm h mh]
  have bound := integral_mono mh.integral_prod_right (integrable_const _) right
  simpa only [integral_const,probReal_univ,one_smul] using bound

end CutOverlaps.History.Cube
end

/-! Finite past conditional entropies are measurable functions of the independent translation. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

theorem same_cell {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (R : Cells V) {a b : U → V} (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {y : U | b y ∈ R.atPoint (a y)} := by
  have eq : {y : U | b y ∈ R.atPoint (a y)} =
      ⋃ E ∈ range R.atPoint, (a ⁻¹' E) ∩ (b ⁻¹' E) := by
    ext y
    constructor
    · intro h
      exact mem_iUnion₂.mpr ⟨_,mem_range_self _,R.mem (a y),h⟩
    intro h
    obtain ⟨_,⟨v,rfl⟩,ha',hb'⟩ := mem_iUnion₂.mp h
    change b y ∈ R.atPoint (a y)
    rw [R.stable ha']
    exact hb'
  rw [eq]
  apply MeasurableSet.biUnion R.finite.countable
  rintro _ ⟨v,rfl⟩
  exact (ha (R.meas v)).inter (hb (R.meas v))

theorem translated_measurable (g : Coding A I) (j : ℕ) :
    Measurable (fun z : (I → ℝ) × Path A => (add g z.1).label 0 j z.2) := by
  refine measurable_pi_lambda _ fun i => ?_
  have m := ((g.measurable i).comp (measurable_snd (α := I → ℝ))).add
    ((measurable_pi_apply i).comp measurable_fst)
  exact ((m.add_const 0).div_const _).floor

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

theorem finite_measurable (g : Coding A I) (p : Process A) (j m : ℕ) :
    Measurable (fun u => (scales g u).cost p j m) := by
  let Y := fun u => (Grid.past A m).pair ((scales g u).atLevel j)
  let T := {w : ((I → ℝ) × Path A) × Path A | w.2 ∈ (Y w.1.1).atPoint w.1.2}
  let U := {w : ((I → ℝ) × Path A) × Path A | w.2 ∈ (Grid.letter A).atPoint w.1.2}
  have mt : MeasurableSet T := by
    have mg := translated_measurable g j
    exact (same_cell (Grid.past A m) (measurable_snd.comp measurable_fst) measurable_snd).inter
      (measurableSet_eq_fun (mg.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (mg.comp measurable_fst))
  have mu : MeasurableSet U :=
    same_cell (Grid.letter A) (measurable_snd.comp measurable_fst) measurable_snd
  have one (P : (I → ℝ) → Cells (Path A)) (mm : MeasurableSet
        {w : ((I → ℝ) × Path A) × Path A | w.2 ∈ (P w.1.1).atPoint w.1.2}) :
      Measurable (fun w : (I → ℝ) × Path A => pointCost p.law univ (P w.1) w.2) := by
    simp only [pointCost,univ_inter]
    exact (Real.measurable_log.comp
      (measurable_measure_prodMk_left (ν := p.law) mm).ennreal_toReal).neg.div_const _
  have all : Measurable (fun w : (I → ℝ) × Path A =>
      score p.law univ (Grid.letter A) (Y w.1) w.2) :=
    (one (fun o => (Y o).pair (Grid.letter A)) (mt.inter mu)).sub (one Y mt)
  unfold Scales.cost entropy
  simp only [setIntegral_univ]
  exact (all.stronglyMeasurable.integral_prod_right' (ν := p.law)).measurable

theorem price_measurable (g : Coding A I) (p : Process A) (j : ℕ) :
    Measurable (fun u => (scales g u).price p j) :=
  Measurable.iInf fun m => finite_measurable g p j m

theorem price_integrable (g : Coding A I) (p : Process A) (j : ℕ)
    (ν : Measure (I → ℝ)) [IsProbabilityMeasure ν] :
    Integrable (fun u => (scales g u).price p j) ν := by
  refine (integrable_const (entropy p.law univ (Grid.letter A) (Grid.past A 0))).mono'
    (price_measurable g p j).aestronglyMeasurable ?_
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg ((scales g u).price_nonneg p j)]
  exact ((scales g u).price_le p j 0).trans (entropy_mono _ MeasurableSet.univ _ (fst _ _))

end CutOverlaps.History.Cube
end

/-! Averaging the full-past conditional costs. The profile is intrinsic and independent of the tree. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

/-- Entropy of the present letter given the full past, the revealed random
translation, and the translated grid. For each translation the full past
is read as the infimum over increasing past windows. -/
def mean (g : Coding A I) (p : Process A) (j : ℕ) :=
  ∫ u, (scales g u).price p j ∂uniform I

theorem mean_nonneg (g : Coding A I) (p : Process A) (j : ℕ) : 0 ≤ mean g p j :=
  integral_nonneg fun u => (scales g u).price_nonneg p j

theorem mean_anti (g : Coding A I) (p : Process A) : Antitone (mean g p) := by
  intro j k h
  exact integral_mono (price_integrable g p k _) (price_integrable g p j _)
    (fun u => (scales g u).price_anti p h)

theorem bounded (g : Coding A I) (p : Process A) : BddBelow (range (mean g p)) := by
  refine ⟨0,?_⟩
  rintro _ ⟨j,rfl⟩
  exact mean_nonneg g p j

def residue (g : Coding A I) (p : Process A) (j : ℕ) := mean g p j - ⨅ k, mean g p k

theorem residue_anti (g : Coding A I) (p : Process A) : Antitone (residue g p) :=
  fun _ _ le => sub_le_sub (mean_anti g p le) le_rfl

theorem residue_nonneg (g : Coding A I) (p : Process A) (j : ℕ) : 0 ≤ residue g p j :=
  sub_nonneg.mpr (ciInf_le (bounded g p) j)

theorem residue_zero (g : Coding A I) (p : Process A) :
    Tendsto (residue g p) atTop (𝓝 0) := by
  have ht := tendsto_atTop_ciInf (mean_anti g p) (bounded g p)
  simpa only [sub_self] using ht.sub_const (⨅ k, mean g p k)

def changeAt (g : Coding A I) (p : Process A) (N : ℕ) (u : I → ℝ) :=
  (scales g u).price p (low N) - (scales g u).price p (highLevel N)

def budget (g : Coding A I) (p : Process A) (N : ℕ) :=
  residue g p (low N) - residue g p (highLevel N)

theorem index_order (N : ℕ) : low N ≤ highLevel N :=
  (Nat.div_le_self _ _).trans (le_self_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide))

theorem budget_nonneg (g : Coding A I) (p : Process A) (N : ℕ) : 0 ≤ budget g p N :=
  sub_nonneg.mpr (residue_anti g p (index_order N))

theorem change_nn (g : Coding A I) (p : Process A) (N : ℕ) (u : I → ℝ) :
    0 ≤ changeAt g p N u :=
  sub_nonneg.mpr ((scales g u).price_anti p (index_order N))

theorem change_integrable (g : Coding A I) (p : Process A) (N : ℕ) :
    Integrable (changeAt g p N) (uniform I) :=
  (price_integrable g p _ _).sub (price_integrable g p _ _)

theorem budget_eq (g : Coding A I) (p : Process A) (N : ℕ) :
    (∫ u, changeAt g p N u ∂uniform I) = budget g p N := by
  rw [budget,residue,residue,sub_sub_sub_cancel_right,mean,mean]
  exact integral_sub (price_integrable g p _ _) (price_integrable g p _ _)

end CutOverlaps.History.Cube
end

/-! The terminal entropy conditions on the entire past and the actual point, without a finite precision assumption. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

open Information

theorem letter_eq (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] : words A 1 = Grid.letter A := by
  apply Cells.ext
  intro x
  ext y
  change block 0 1 y = block 0 1 x ↔ y 0 = x 0
  constructor
  · intro e
    simpa only [block,Fin.val_zero,Nat.cast_zero,add_zero] using congrFun e 0
  intro h
  funext j
  rw [show j = 0 from Subsingleton.elim _ _]
  simpa only [block,Fin.val_zero,Nat.cast_zero,add_zero] using h

variable [MeasurableSpace X] [BorelSpace X] (s : Presentation f I)
    (meas : Measurable s.point) (p : Process A)

theorem hidden_le (u : I → ℝ) (j : ℕ) :
    hiddenRate p (s.observed meas) ≤ (scales s.coding u).price p j := by
  apply le_ciInf
  intro m
  obtain ⟨R,hR⟩ := (shifted s u).grid_reading meas 0 j
  refine (ciInf_le (observed_below p (s.observed meas)) m).trans ?_
  have h := (s.observed meas).cost_le p.law (words A 1) (Grid.past A m) R
  change (s.observed meas).read R = _ at hR
  unfold observedCost
  rw [hR,letter_eq] at h
  rw [letter_eq]
  exact h

variable [CompactSpace X]

theorem price_upper {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u, (scales s.coding u).price p j ≤
      hiddenRate p (s.observed meas) + ε := by
  let Y := s.observed meas
  have third : 0 < ε/3 := by positivity
  obtain ⟨m,hm⟩ := exists_lt_of_ciInf_lt
    (show (⨅ m, observedCost p Y m) < hiddenRate p Y + ε/3 from lt_add_of_pos_right _ third)
  obtain ⟨R,hr⟩ := Y.near_cost p.law (words A 1) (Grid.past A m) third
  obtain ⟨a,pa,read⟩ := Sets.Scan.Sampled.approximate p.law Y R third
  have small : ∀ᶠ j in atTop, 2*period j < a := by
    have zero : Tendsto (fun j => 2*period j) atTop (𝓝 0) := by
      simpa only [mul_zero] using Ball.periods_zero.const_mul 2
    exact zero.eventually_lt_const pa
  filter_upwards [small] with j tiny
  intro u
  let T := (scales s.coding u).atLevel j
  have cheap : entropy p.law univ (Y.read R) T ≤ ε/3 :=
    read T fun _ _ h => (diameter u j h).trans_lt tiny
  have ex := (Dictionary.Shared.signal p.law (words A 1) ((Grid.past A m).pair T) (Y.read R)).trans
    (add_le_add (entropy_mono p.law MeasurableSet.univ _
      (((fst _ (Y.read R)).trans (fst (Grid.past A m) T)).pair (snd _ _)))
      ((entropy_mono p.law MeasurableSet.univ _ (snd (Grid.past A m) T)).trans cheap))
  apply ((scales s.coding u).price_le p j m).trans
  rw [Scales.cost,←letter_eq]
  change _ ≤ hiddenRate p Y + ε
  unfold observedCost at hm
  linarith only [ex,hr,hm]

theorem hidden_eq :
    (⨅ j, mean s.coding p j) = hiddenRate p (s.observed meas) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε pos
    obtain ⟨j,hj⟩ := (price_upper s meas p pos).exists
    apply (ciInf_le (bounded s.coding p) j).trans
    have h := integral_mono (price_integrable s.coding p j (uniform I))
      (integrable_const _) hj
    simpa only [integral_const,probReal_univ,one_smul] using h
  apply le_ciInf
  intro j
  have h := integral_mono (integrable_const _)
    (price_integrable s.coding p j (uniform I)) (fun u => hidden_le s meas p u j)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem residue_formula (j : ℕ) :
    residue s.coding p j =
    (∫ u, (⨅ m, entropy p.law univ (Grid.letter A)
      ((Grid.past A m).pair ((scales s.coding u).atLevel j))) ∂uniform I)
      - hiddenRate p (s.observed meas) := by
  rw [residue,hidden_eq s meas p]
  rfl

end CutOverlaps.History.Cube
end

/-! A single shift controls both the entropy drop and the coarse boundary mass. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

theorem select {U : Type*} [MeasurableSpace U] {ν : Measure U} [IsProbabilityMeasure ν]
    {F G : U → ℝ} (hf : Integrable F ν) (hg : Integrable G ν)
    (nf : ∀ u, 0 ≤ F u) (ng : ∀ u, 0 ≤ G u)
    {a b : ℝ} (ea : (∫ u, F u ∂ν) = a) (eb : (∫ u, G u ∂ν) ≤ b) (pb : 0 < b) :
    ∃ u, F u ≤ 2*a ∧ G u ≤ 2*b := by
  have na := (integral_nonneg (μ:=ν) nf).trans_eq ea
  rcases na.eq_or_lt with h | pa
  · have ae : ∀ᵐ u ∂ν, F u = 0 :=
      (integral_eq_zero_iff_of_nonneg nf hf).mp (ea.trans h.symm)
    obtain ⟨u,hu,small⟩ := exists_notMem_null_le_integral hg (ae_iff.mp ae)
    have z : F u = 0 := not_not.mp hu
    exact ⟨u,by rw [z,←h,mul_zero],(small.trans eb).trans (by linarith)⟩
  have c := hf.const_mul b
  have d := hg.const_mul a
  obtain ⟨u,hu⟩ := exists_le_integral (c.add d)
  simp only [Pi.add_apply] at hu
  rw [integral_add c d,integral_const_mul,integral_const_mul,ea] at hu
  change b * F u + a * G u ≤ _ at hu
  have bd := hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left eb na))
  refine ⟨u,le_of_mul_le_mul_left ?_ pb,le_of_mul_le_mul_left ?_ pa⟩
  · linarith only [bd,mul_nonneg na (ng u)]
  linarith only [bd,mul_nonneg pb.le (nf u)]

theorem choose_shift (g : Coding A I) (p : Process A) (big : 6 ≤ N) :
    ∃ u, changeAt g p N u ≤ 2 * budget g p N ∧
      edgeLoss g p (low N) u ≤ 2 * (((Fintype.card I:ℝ)+1)/((N:ℝ)+1)) := by
  have large := low_big big
  apply select (change_integrable g p N) (loss_integrable g p _)
    (change_nn g p N) (fun _ => measureReal_nonneg) (budget_eq g p N) _ (by positivity)
  exact (loss_bound g p (show 4 ≤ low N by omega)).trans
    ((div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (by exact_mod_cast large : (N:ℝ)+1 ≤ low N)).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)))

end CutOverlaps.History.Cube
end

/-! Mixed recoveries use a common deterministic phase for the two middle grids and a vector phase for both end grids. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

variable {u : I → ℝ}

theorem input (d : g.Distortion D)
    (gap : (2:ℝ)^(D*(i+1)) * period (mid N) ≤ radius (low N)) :
    (add g u).precision ((words A i).pair (g.cell θ (mid N))) i (radius (low N)) := by
  intro x y h j
  have raw := Coding.within_of_cell (g := g) (θ := θ) (k := mid N) (x := x) (y := y) h.2
  simp only [add,add_sub_add_right_eq_sub]
  exact (d.backward i x y _ h.1 (period_pos _).le raw j).trans gap

theorem output (d : g.Distortion D)
    (gap : (2:ℝ)^(D*(i+1)) * period (highLevel N) ≤ radius (fine N)) :
    g.precision ((words A i).pair (Grid.moved ((scales g u).atLevel (highLevel N)) i)) 0
      (radius (fine N)) := by
  intro x y h j
  have raw := Coding.within_of_cell (g := add g u) (θ := 0) (k := highLevel N)
    (x := shift i x) (y := shift i y) h.2
  rw [Coding.shift_zero,Coding.shift_zero]
  exact (d.forward i x y _ h.1 (period_pos _).le ((within u).mp raw) j).trans gap

def loss (g : Coding A I) (p : Process A) (θ : ℝ) (u : I → ℝ) (N i : ℕ) : ℝ :=
  entropy p.law univ (Grid.moved ((scales g u).atLevel (low N)) i)
    ((words A i).pair (g.cell θ (mid N))) +
  entropy p.law univ (g.cell θ (fine N))
    ((words A i).pair (Grid.moved ((scales g u).atLevel (highLevel N)) i))

theorem loss_le (d : g.Distortion D) (good : g.Good p.law θ) (big : 6 ≤ N)
    (edgeSmall : edgeLoss g p (low N) u ≤ 2 * (((Fintype.card I:ℝ)+1)/((N:ℝ)+1)))
    (large : 3*Fintype.card I + 2 ≤ C)
    (gap₁ : (2:ℝ)^(D*(i+1)) * period (mid N) ≤ radius (low N))
    (gap₂ : (2:ℝ)^(D*(i+1)) * period (highLevel N) ≤ radius (fine N)) :
    loss g p θ u N i ≤ C/((N:ℝ)+1) * bits (1/Phase.count I) := by
  have a := input (θ := θ) (u := u) d gap₁
  have b := output (u := u) d gap₂
  have l := ((add g u).safe_lists 0 a).rare p.law (count_pos I) ((add g u).safe_read 0 a)
  have r := (g.safe_lists θ b).rare p.law (count_pos I) (g.safe_read θ b)
  rw [Coding.moved_zero] at r
  refine (add_le_add l r).trans ?_
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (list_price_nonneg (count_pos I))
  rw [p.shift_measure ((add g u).edge_measurable _ _ _)]
  apply (add_le_add edgeSmall (good.mass 0 (fine_power N) (by omega) (fine_big N))).trans
  rw [←mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right (by linarith only [large]) (by positivity)

theorem total_loss (nn : 0 ≤ C) (size : (m:ℝ) ≤ C*N)
    (step : ∀ i < m, loss g p θ u N i ≤ C/((N:ℝ)+1) * bits (1/Phase.count I)) :
    (∑ i ∈ Finset.range m, loss g p θ u N i) ≤ Grid.allowance C (Phase.count I) := by
  refine (Finset.sum_le_sum (fun i hi => step i (Finset.mem_range.mp hi))).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←mul_assoc,←mul_div_assoc]
  have b : (m:ℝ)*C/((N:ℝ)+1) ≤ C*C :=
    (div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right size nn,mul_self_nonneg C])
  have q := list_price_nonneg (count_pos I)
  unfold Grid.allowance
  linarith only [nn,q,mul_le_mul_of_nonneg_right b q]

end CutOverlaps.History.Cube
end

/-! The stationary entropy trace keeps the original comparisons on both middle grids. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

variable {u : I → ℝ}

variable {b h : ℕ}

theorem trace (g : Coding A I) (p : Process A) (θ : ℝ) (u : I → ℝ) (N : ℕ)
    (len : h ≤ j) (Y : Cells (Path A))
    (nonneg : 0 ≤ C) (size : ((b+j:ℕ):ℝ) ≤ C*N)
    (dropSmall : changeAt g p N u ≤ 2 * budget g p N)
    (lossSmall : (∑ i ∈ Finset.range (b+j), loss g p θ u N i) ≤ C) :
    ∃ m, Nonempty (Grid.Trace p.law (words A b) (staticView (g.scales θ) N m b len Y)
      C (2*budget g p N) N) := by
  let h := scales g u
  obtain ⟨m,all⟩ := h.uniform p N C nonneg
  refine ⟨m,⟨{
    m := b+j
    history := history A m
    letter := Grid.moved (Grid.letter A)
    lo := Grid.moved (h.atLevel (low N))
    hi := Grid.moved (h.atLevel (highLevel N))
    start := ?_
    advance := fun i _ => history_next m i
    reads := history_reads m b j
    size := size
    profile := ?_
    errors := ?_ }⟩⟩
  · change Grid.past A m = (Grid.past A m).pair (blank _)
    rw [Cells.pair_comm,pair_unit]
  · intro i _
    apply (all i).trans
    refine add_le_add ?_ le_rfl
    change (h.price p (low N) - h.terminal p) - (h.price p (highLevel N) - h.terminal p) ≤ _
    rw [sub_sub_sub_cancel_right]
    exact dropSmall
  apply le_trans _ lossSmall
  refine Finset.sum_le_sum fun i _ => ?_
  exact add_le_add (entropy_mono _ MeasurableSet.univ _
    (((fst _ _).trans (history_sees m i)).pair (snd _ _)))
    (entropy_mono _ MeasurableSet.univ _ (((fst _ _).trans (history_sees m i)).pair (snd _ _)))

end CutOverlaps.History.Cube
end

/-! Each geometric trial gives a genuine point experiment with the averaged profile. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

variable {u : I → ℝ}

universe uX uS
variable {ι : Type*} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    [Nonempty A] {ε η : ℝ} {e : Ends p ν ε η}
    {b q : ℕ} {F V : Cells (Path A)}

theorem plot (t : StationaryTrial.{uX,uS,_,_} (g.scales θ) e b N F V C β (Phase.count I))
    (d : g.Distortion D) (good : g.Good p.law θ) (big : 6 ≤ N)
    (large : 3*Fintype.card I + 2 ≤ C) (hC : 0 ≤ C)
    (gap : ∀ i : ℕ, (i:ℝ) ≤ C*N →
      (2:ℝ)^(D*(i+1)) * period (mid N) ≤ radius (low N) ∧
      (2:ℝ)^(D*(i+1)) * period (highLevel N) ≤ radius (fine N)) :
    Nonempty (Plot.{uX,uS,_,_} e b N F V (Grid.allowance C (Phase.count I)) (2*budget g p N) β) := by
  let K := Grid.allowance C (Phase.count I)
  have hq := count_pos I
  have hk := hC.trans (allowance_length hq _)
  have size : ((b+t.n:ℕ):ℝ) ≤ K*N :=
    t.size.trans (mul_le_mul_of_nonneg_right (allowance_length hq _) (Nat.cast_nonneg _))
  obtain ⟨u,cheap,small⟩ := choose_shift g p big
  have cost : (∑ i ∈ Finset.range (b+t.n), loss g p θ u N i) ≤ K := by
    apply total_loss hC t.size
    intro i hi
    obtain ⟨first,last⟩ := gap i ((Nat.cast_le.mpr hi.le).trans t.size)
    exact loss_le d good big small large first last
  obtain ⟨m,⟨tr⟩⟩ := trace g p θ u N t.len t.Y hk size cheap cost
  let view := staticView (g.scales θ) N m b t.len t.Y
  let law := fst_law t.aux p.law
  refine ⟨{
    j := t.j
    a := t.a
    S := t.S
    shiftLaw := t.aux
    v := view.lift law.measurable
    directions := staticDirections (g.scales θ) N m t.len t.Y t.after
    short := rfl
    trace := tr.lift law
    rough := ?_
    flag := t.flag
    binary := t.binary
    pieces := t.pieces }⟩
  have upper := t.rough.price t.a.sample hq MeasurableSet.univ
  rw [probReal_univ,one_mul] at upper
  let R := F.pair (((continuation A b t.n).pair (blank _)).pair t.Y)
  change entropy (t.a.sample.prod t.aux) univ
    (((g.scales θ).atLevel (mid N)).read measurable_fst) (R.read measurable_fst) ≤ K
  rw [read_entropy,(fst_law t.aux t.a.sample).map_eq]
  exact upper.trans (allowance_rough hC hq)

end CutOverlaps.History.Cube
end

/-! The remote conditional entropy estimate with its actual averaged charge. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

variable {u : I → ℝ}

universe uX uS
variable {ι : Type*} {ν : ι → Measure (Future A)} [∀ i, IsProbabilityMeasure (ν i)]
    [Nonempty A] {ε η : ℝ} {e : Ends p ν ε η}
    {b q : ℕ} {F V : Cells (Path A)}

variable {Y : Type*} [MetricSpace Y] [CompactSpace X]

def Charges (s : Presentation f I) (e : Ends p ν ε η) (C : ℝ) (N : ℕ) : Prop :=
  ∀ b ≤ N, ∀ F V : Cells (Path A), (words A b).refines F →
    (productLabel f b).refines V →
    Accurate f b F (tolerance (magnitude N / 2)) →
    Apart f b V (tolerance (magnitude N ^ 4)) →
    ∃ j, entropy (ProbabilityTheory.cond p.law (e.rejected j b N)ᶜ) univ V F ≤
      C * (1 + (N:ℝ) * budget s.coding p N)

theorem charges (r : Phase.Reports.{uX,_,_,_,_} s θ e)
    (good : s.coding.Good p.law θ) (ext : Extension f Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N in atTop, Charges s e C N := by
  obtain ⟨C,β,pos,h⟩ := r
  obtain ⟨D,room⟩ := ext.room
  let K := max C (3*(Fintype.card I:ℝ)+2)
  have large : 3*Fintype.card I+2 ≤ K := le_max_right _ _
  have hK : 0 ≤ K := le_trans (by positivity) large
  let L := Grid.allowance K (Phase.count I)
  let J := max (max L (24/β)) (4*e.D)
  have hJ : 0 ≤ J :=
    ((hK.trans (allowance_length (count_pos I) _)).trans (le_max_left _ _)).trans
      (le_max_left _ _)
  have nonneg := Grid.constant_nonneg hJ
  have d := s.distortion room
  have all := Coding.all_recoveries d good
    (show 2*Fintype.card I ≤ K by linarith only [large,Nat.cast_nonneg (α:=ℝ) (Fintype.card I)])
  refine ⟨2*Grid.constant J+1,by positivity,?_⟩
  filter_upwards [h,all,eventually_ge_atTop 6,gaps K (D+1),Grid.large_scale pos]
    with N hn recovers big gap scale
  intro b len F V word product acc apart
  obtain ⟨t⟩ := hn b len F V word product acc apart
  let w := t.stationary (by omega) acc (le_max_left _ _) recovers
  obtain ⟨z⟩ := plot w d good big large hK gap
  let u := z.trial.trial word scale
  refine ⟨u.j,(u.witness.certificate.charge hJ
    (mul_nonneg (by norm_num) (budget_nonneg _ _ _)) word product).trans ?_⟩
  have a := mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (budget_nonneg s.coding p N)
  change Grid.constant J * _ ≤ _
  linarith only [a,nonneg]

end CutOverlaps.History.Cube
end

/-! A single event depending only on the word works simultaneously for all candidate reports and partitions. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

variable {u : I → ℝ}

universe uX uS
variable {ι : Type*} {ν : ι → Measure (Future A)} {ε η : ℝ} {e : Ends p ν ε η}
    {b q : ℕ} {F V : Cells (Path A)}

/-- The spelling is kept only if it passes every experiment. Quantification
over the experiments is inside a finite-word predicate. -/
def retainedWords (e : Ends p ν ε η) (b N : ℕ) : Set (Word A b) :=
  {w | ∀ j, w ∉ discarded p (ν j) e.D ε b ∧ wordFloor (Fintype.card A) N ≤ wordProb p w}

def accepted (e : Ends p ν ε η) (b N : ℕ) := block 0 b ⁻¹' retainedWords e b N

omit [MeasurableSingletonClass A] in
theorem accepted_iff :
    x ∈ accepted e b N ↔ ∀ j, x ∉ e.rejected j b N := by
  change (∀ j, block 0 b x ∉ discarded p (ν j) e.D ε b ∧
    wordFloor (Fintype.card A) N ≤ wordProb p (block 0 b x)) ↔
    ∀ j, ¬(block 0 b x ∈ discarded p (ν j) e.D ε b ∨
      wordProb p (block 0 b x) < wordFloor (Fintype.card A) N)
  simp only [not_or,not_lt]

theorem accepted_measurable (e : Ends p ν ε η) (b N : ℕ) : MeasurableSet (accepted e b N) :=
  prefix_measurable fun w => w ∈ retainedWords e b N

omit [MeasurableSingletonClass A] in
theorem accepted_cover (e : Ends p ν ε η) (b N : ℕ) :
    (accepted e b N)ᶜ ⊆ e.minus ∪ (shift b ⁻¹' e.plus) ∪
      light p b (wordFloor (Fintype.card A) N) := by
  intro x hx
  obtain ⟨j,hj⟩ := not_forall.mp (mt accepted_iff.mpr hx)
  exact e.rejected_cover j b N (not_not.mp hj)

theorem accepted_large [Nonempty A] (e : Ends p ν ε η) (small : η ≤ 1/8) (pos : 1 ≤ N) (len : b ≤ N) :
    1/2 ≤ p.law.real (accepted e b N) := by
  have bad : p.law.real (accepted e b N)ᶜ ≤ 2*η + (1/4:ℝ)^N := by
    refine (measureReal_mono (accepted_cover e b N)).trans ?_
    refine (measureReal_union_le _ _).trans (add_le_add ?_ (light_decay p len))
    refine (measureReal_union_le _ _).trans ?_
    rw [p.shift_measure e.mplus,two_mul]
    exact add_le_add e.small_minus e.small_plus
  rw [measureReal_compl (accepted_measurable _ _ _),probReal_univ] at bad
  have bound : (1/4:ℝ)^N ≤ (1/4:ℝ)^1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) pos
  rw [pow_one] at bound
  linarith only [bad,bound,small]

theorem restricted {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {S T : Set α} (mS : MeasurableSet S)
    (mT : MeasurableSet T) (incl : S ⊆ T) (size : 1/2 ≤ μ.real S)
    (V F : Cells α) : entropy (ProbabilityTheory.cond μ S) univ V F ≤
      2 * entropy (ProbabilityTheory.cond μ T) univ V F := by
  have hp : 0 < μ.real S := (by norm_num : (0:ℝ) < 1/2).trans_le size
  have ht := hp.trans_le (measureReal_mono incl)
  letI := conditioned_prob hp
  letI := conditioned_prob ht
  apply local_comparison V F (by norm_num)
  intro E _ W _
  rw [conditional_real μ mS,conditional_real μ mT]
  have a := measureReal_mono (μ:=μ) (inter_subset_inter_left (E ∩ W) incl)
  have t : μ.real T ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  calc
    _ ≤ μ.real (T ∩ (E ∩ W)) / (1/2) :=
      (div_le_div_of_nonneg_right a hp.le).trans
        (div_le_div_of_nonneg_left measureReal_nonneg (by norm_num) size)
    _ = 2 * μ.real (T ∩ (E ∩ W)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_div_self measureReal_nonneg ht t) (by norm_num)

end CutOverlaps.History.Cube
end

/-! The tree estimate with simultaneous exceptional events and one common good-word event. -/

noncomputable section
open Set Metric Filter Topology Function MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Cube

open Components Phase Grid Cells
variable {A I X : Type*} [MeasurableSpace A] [Fintype I]
    [MetricSpace X] {f : A → Action X}
    {s : Presentation f I} {g : Coding A I}
    {N i j m k D : ℕ} {C θ β : ℝ} {x y : Path A}

variable [MeasurableSingletonClass A] [Fintype A] {p : Process A}

variable [Nonempty A] {ι Y : Type*} [MetricSpace Y] [CompactSpace X]
    {labels : ℕ → Cells (Path A)} {initial separated : ℕ → Cells (Path A) → ℝ → Prop}

def Tree (p : Process A) (g : Coding A I) (labels : ℕ → Cells (Path A))
    (initial separated : ℕ → Cells (Path A) → ℝ → Prop) : Prop :=
  ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ minus plus : Set (Path A),
    MeasurableSet minus ∧ MeasurableSet plus ∧
    p.law.real minus ≤ η ∧ p.law.real plus ≤ η ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, ∃ keep : Set (Word A b),
      1/2 ≤ p.law.real (block 0 b ⁻¹' keep) ∧
      (block 0 b ⁻¹' keep)ᶜ ⊆ minus ∪ (shift b ⁻¹' plus) ∪
        light p b (wordFloor (Fintype.card A) N) ∧
      ∀ F V : Cells (Path A), (words A b).refines F → (labels b).refines V →
        initial b F (tolerance (magnitude N / 2)) →
        separated b V (tolerance (magnitude N ^ 4)) →
        entropy (ProbabilityTheory.cond p.law (block 0 b ⁻¹' keep)) univ V F ≤
          C * (1 + (N:ℝ) * (residue g p (low N) - residue g p (highLevel N)))

theorem floor_eq (A : Type*) [Fintype A] (N : ℕ) :
    wordFloor (Fintype.card A) N =
      tolerance ((2 + Real.log (Fintype.card A) / Real.log 2) * N) := by
  rw [wordFloor,tolerance,Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  congr 1
  have n := log_two_pos.ne'
  field_simp

universe uX

theorem estimate (ext : Extension f Y) (good : s.coding.Good p.law θ)
    (cuts : ι → ℕ → ℤ) (k : ℕ) (R : ι → Set (Path A))
    {δ ε : ℝ} (hδ : 0 < δ) (hm : ∀ j, MeasurableSet (R j))
    (mass : ∀ j, δ ≤ (p.reference (cuts j) k).real (R j)) (pos : 0 < ε)
    (tests : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ e : Ends p (CutOverlaps.selected p cuts k R) ε η,
      Phase.Reports.{uX,_,_,_,_} s θ e)
    (same : ∀ b, (productLabel f b).refines (labels b))
    (read : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, ∀ F, initial b F (tolerance (magnitude N / 2)) →
      Accurate f b F (tolerance (magnitude N / 2)))
    (sep : ∀ᶠ N : ℕ in atTop, ∀ b ≤ N, ∀ V, separated b V (tolerance (magnitude N ^ 4)) →
      Apart f b V (tolerance (magnitude N ^ 4))) :
    Tree p s.coding labels initial separated := by
  letI := selected_probability p cuts k R hδ mass
  filter_upwards [tests,Geometric.small_errors,self_mem_nhdsWithin] with η all small hη
  obtain ⟨e⟩ := selected_ends p cuts k R hδ hm mass pos (show 0 < η from hη)
  obtain ⟨C,hC,cost⟩ := charges (all e) good ext
  refine ⟨e.minus,e.plus,e.mminus,e.mplus,e.small_minus,e.small_plus,2*C,by positivity,?_⟩
  filter_upwards [cost,read,sep,eventually_ge_atTop 1] with N price reads seps big
  intro b h
  have size := accepted_large e small big h
  refine ⟨retainedWords e b N,size,accepted_cover e b N,?_⟩
  intro F V word prod acc apart
  obtain ⟨j,hj⟩ := price b h F V word ((same b).trans prod)
    (reads b h F acc) (seps b h V apart)
  have inside : accepted e b N ⊆ (e.rejected j b N)ᶜ := fun _ hx => accepted_iff.mp hx j
  rw [mul_assoc]
  exact (restricted p.law (accepted_measurable e b N) (e.rejected_measurable j b N).compl
    inside size V F).trans (mul_le_mul_of_nonneg_left hj (by norm_num))

end CutOverlaps.History.Cube
end
