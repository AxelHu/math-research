import CutOverlaps.JunctionCompatibility
import CutOverlaps.JunctionLabels
import CutOverlaps.SceneSeparation

/-! Uniform packet tests. The auxiliary word law and the exponential rate precede the choice of the upper endpoint of the scale window. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal RealInnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mission
open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
open Components Phase Past Past.Dynamic Past.Quotient Packet Module Orbit CompactTurn
open WordTurn Offer
open Similarities Flight Contact
variable {A E K : Type*} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [FiniteDimensional ℝ E] [Fintype K] {S : Similarities A E}
    {p : Law A} {W : Submodule ℝ E} {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {j h n g : ℕ} {B C D δ κ a r t β : ℝ}

variable [BorelSpace E] [MeasurableSingletonClass A] [Countable A] [Nonempty A]

open Aim
variable {Q : Finset (Tag A)} {ν : ∀ g, Measure (Word A g)}

theorem schedule (d : IntegrableWords p S) (po : o ∈ S.carrier p) (w : S.stable p W)
    (arc : Flight.ArcTest S p W) (law : Series p (marker S e) β ν)
    (Q : Finset (Tag A)) (pc : 1 ≤ C) (pr : 0 < r) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ h₀ : ℕ, ∀ B : ℝ, 0 < B → ∀ᶠ n : ℕ in atTop,
      ∀ h ≥ h₀, ((h+h:ℕ):ℝ) ≤ window B n →
        Fees p S W e o Q (ν (size n)) C τ r n h := by
  obtain ⟨δ,κ,D,_,pk,pd,all⟩ := Signal.prepare d po w arc e Q pc pr
  obtain ⟨u,ok⟩ := eventually_atTop.mp (all.and (fixed_width pk C))
  refine ⟨rate κ,rate_pos pk,u,fun B pb => ?_⟩
  filter_upwards [timing d law pd pb] with n fit
  intro h hh top
  haveI := law.prob (size n)
  obtain ⟨⟨room,small,ready⟩,early⟩ := ok h hh
  obtain ⟨lg,safe,t,test,pt,prec⟩ := fit h top
  exact fees n pk pr (ready lg safe test pt prec)
    (half_margin rfl (by positivity) (zero_le_one.trans pc) early room small)
end Mission
end CutOverlaps.History.Junction
end

/-! From one-sided variation to a region with factor-two domination. Singular mass is harmless. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

theorem region [IsProbabilityMeasure μ] [IsFiniteMeasure ν] (h : Excess μ ν ε) :
    ∃ B : Set X, MeasurableSet B ∧ μ.restrict B ≤ (2:ℝ≥0∞) • ν ∧
      μ.real Bᶜ ≤ 2*ε := by
  let R := (2:ℝ≥0∞) • ν
  letI : IsFiniteMeasure R := ⟨by simp [R]; finiteness⟩
  obtain ⟨B,m,a,b⟩ := hahn_decomposition R μ
  refine ⟨B,m,Measure.le_iff.mpr (fun U u => ?_),?_⟩
  · rw [Measure.restrict_apply u]
    exact (a _ (u.inter m) inter_subset_right).trans (measure_mono inter_subset_left)
  have hi := ENNReal.toReal_mono (measure_ne_top μ _) (b Bᶜ m.compl (Subset.refl _))
  change R.real Bᶜ ≤ μ.real Bᶜ at hi
  rw [show R = _ from rfl, measureReal_ennreal_smul_apply,ENNReal.toReal_ofNat] at hi
  linarith only [hi,h Bᶜ m.compl]

theorem lose [IsProbabilityMeasure μ] {F : X → Y} {G : Set X} (mf : Measurable F)
    (mg : MeasurableSet G) (low : μ.real Gᶜ ≤ ε) :
    Excess (μ.map F) ((μ.restrict G).map F) ε := by
  intro U u
  rw [map_measureReal_apply mf u,map_measureReal_apply mf u,measureReal_restrict_apply' mg]
  have hi : μ.real ((F ⁻¹' U) \ G) ≤ ε := (measureReal_mono (diff_subset_compl ..)).trans low
  linarith only [hi,measureReal_inter_add_diff (μ:=μ) (s:=F ⁻¹' U) mg]
end Mission
end CutOverlaps.History.Junction
end

/-! Discard rows, preserving their original relative weights. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

variable [IsProbabilityMeasure α] [IsProbabilityMeasure ξ]
    {G : Set Y} {B : Set (Y × Z)}

def kept (ξ : Measure Z) (G : Set Y) (B : Set (Y × Z)) :=
  {y ∈ G | 1/2 ≤ ξ.real (row B y)}

theorem kept_high (m : MeasurableSet B)
    (low : (α.prod ξ).real Bᶜ ≤ ε) (high : α.real Gᶜ ≤ ζ) :
    α.real (kept ξ G B)ᶜ ≤ ζ + 2*ε := by
  let f := fun y => ξ.real (row Bᶜ y)
  have nn : 0 ≤ᵐ[α] f := Eventually.of_forall fun _ => measureReal_nonneg
  have h := mul_meas_ge_le_integral_of_nonneg nn (row_i m.compl) (1/2)
  rw [section_cost m.compl] at low
  have sub : (kept ξ G B)ᶜ ⊆ Gᶜ ∪ {y | 1/2 ≤ f y} := by
    intro y hy
    by_cases gy : y ∈ G
    · right
      change 1/2 ≤ ξ.real (row Bᶜ y)
      have e : row Bᶜ y = (row B y)ᶜ := rfl
      rw [e,measureReal_compl (show MeasurableSet (row B y) from measurable_prodMk_left m),probReal_univ]
      have lt : ξ.real (row B y) < 1/2 := lt_of_not_ge (fun z => hy ⟨gy,z⟩)
      linarith only [lt]
    exact Or.inl gy
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  exact add_le_add high (by linarith only [h,low])
end Mission
end CutOverlaps.History.Junction
end

/-! Reinsert what the observation forgot by the posterior of the original restricted process. The change of weight depends only on the recorded data. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

variable {F : X → Y} {B : Set Y} {G : Set X} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure α]

theorem lift (mf : Measurable F)
    (dom : α.restrict B ≤ (2:ℝ≥0∞) • ((μ.restrict G).map F)) :
    ∃ ρ : Measure X, IsFiniteMeasure ρ ∧ ρ ≤ (2:ℝ≥0∞) • μ.restrict G ∧
      ρ.map F = α.restrict B ∧ ∃ r : Y → ℝ≥0∞, Measurable r ∧
        ρ = ((2:ℝ≥0∞) • μ.restrict G).withDensity (r ∘ F) := by
  let ζ := (2:ℝ≥0∞) • μ.restrict G
  letI : IsFiniteMeasure ζ := ⟨by simp [ζ]; finiteness⟩
  let Q := ζ.map F
  let r := (α.restrict B).rnDeriv Q
  have mr : Measurable r := Measure.measurable_rnDeriv _ _
  have le : α.restrict B ≤ Q := by
    rw [show Q = ((2:ℝ≥0∞) • μ.restrict G).map F from rfl,Measure.map_smul]
    exact dom
  have one : r ≤ᵐ[Q] 1 := Measure.rnDeriv_le_one_of_le le
  have hi : r ∘ F ≤ᵐ[ζ] 1 := ae_of_ae_map mf.aemeasurable one
  have bound : ζ.withDensity (r ∘ F) ≤ ζ :=
    (withDensity_mono hi).trans_eq (by simp)
  refine ⟨_,isFiniteMeasure_of_le _ bound,bound,?_,r,mr,rfl⟩
  have e : (ζ.withDensity (r ∘ F)).map F = Q.withDensity r := by
    apply Measure.ext
    intro U m
    rw [Measure.map_apply mf m,withDensity_apply _ (mf m),withDensity_apply _ m,
      show Q = ζ.map F from rfl,setLIntegral_map m mr mf]
    rfl
  exact e.trans ((α.restrict B).withDensity_rnDeriv_eq Q (Measure.absolutelyContinuous_of_le le))
end Mission
end CutOverlaps.History.Junction
end

/-! The one-sided comparison is stable under product with a probability measure on either side. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

theorem push {F : X → Y} (hf : Measurable F) (h : Excess μ ν ε) :
    Excess (μ.map F) (ν.map F) ε := by
  intro U m
  rw [map_measureReal_apply hf m,map_measureReal_apply hf m]
  exact h _ (hf m)

theorem product [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (α : Measure Y) [IsProbabilityMeasure α] (h : Excess μ ν ε) :
    Excess (μ.prod α) (ν.prod α) ε := by
  have e := push measurable_swap (h.prod (μ:=α))
  rwa [Measure.prod_swap,Measure.prod_swap] at e

variable [SFinite μ] [SFinite α]

theorem push_pair {F : Y → Z} (m : Measurable F) :
    (μ.prod α).map (fun x => (x.1,F x.2)) = μ.prod (α.map F) := by
  have eq := Measure.map_prod_map μ α measurable_id m
  rw [Measure.map_id] at eq
  exact eq.symm
end Mission
end CutOverlaps.History.Junction
end

/-! Reweighting by a function of just the target keeps the conditional law of all hidden variables. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

variable {B : Set (Y × Z)} {F : X → Y × Z} {G : Set Y}

def weight (ξ : Measure Z) (G : Set Y) (B : Set (Y × Z)) (y : Y) :=
  if y ∈ G then (ξ (row B y))⁻¹ else 0

theorem fibre [MeasurableSingletonClass Y] (mf : Measurable F)
    (k : Y → ℝ≥0∞) (μ : Measure X) (y : Y) :
    (μ.withDensity (fun x => k (F x).1)).map (Prod.fst ∘ F) {y} =
      k y * μ.map (Prod.fst ∘ F) {y} := by
  have m := measurable_fst.comp mf
  rw [Measure.map_apply m (measurableSet_singleton y),Measure.map_apply m (measurableSet_singleton y),
    withDensity_apply _ (m (measurableSet_singleton y)),←setLIntegral_const]
  apply setLIntegral_congr_fun (m (measurableSet_singleton y))
  intro x hx
  exact congrArg k (show (F x).1 = y from hx)

theorem section_mass [MeasurableSingletonClass Y] [SFinite ξ]
    (mf : Measurable F) (e : μ.map F = (α.prod ξ).restrict B) (y : Y) :
    μ.map (Prod.fst ∘ F) {y} = α {y} * ξ (row B y) := by
  rw [←Measure.map_map measurable_fst mf,e,Measure.map_apply measurable_fst
    (measurableSet_singleton y), Measure.restrict_apply
    (measurable_fst (measurableSet_singleton y))]
  have eq : Prod.fst ⁻¹' ({y}:Set Y) ∩ B = {y} ×ˢ row B y := by
    ext ⟨u,v⟩
    change (u = y ∧ (u,v) ∈ B) ↔ u = y ∧ (y,v) ∈ B
    exact and_congr_right (fun h => by rw [h])
  rw [eq,Measure.prod_prod]
end Mission
end CutOverlaps.History.Junction
end

/-! An explicit change of law by rows with acceptance at least one half restores exactly the original word masses. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

variable [IsProbabilityMeasure ξ] {B : Set (Y × Z)} {F : X → Y × Z} {G : Set Y}

omit [MeasurableSpace Y] in
theorem weight_bound (ξ : Measure Z) [IsProbabilityMeasure ξ] (G : Set Y)
    (B : Set (Y × Z)) (y : Y) : weight ξ (kept ξ G B) B y ≤ 2 := by
  unfold weight
  split
  · rename_i h
    apply ENNReal.inv_le_iff_inv_le.mpr
    have t := ENNReal.ofReal_le_ofReal h.2
    rw [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,ENNReal.ofReal_ofNat,one_div] at t
    exact t
  exact zero_le _

variable [Countable Y] [MeasurableSingletonClass Y]

theorem exact_weight (mf : Measurable F) (e : μ.map F = (α.prod ξ).restrict B) (G : Set Y) :
    let D := kept ξ G B
    let σ := μ.withDensity (fun x => weight ξ D B (F x).1)
    σ ≤ (2:ℝ≥0∞) • μ ∧ σ.map (Prod.fst ∘ F) = α.restrict D := by
  let D := kept ξ G B
  constructor
  · rw [←withDensity_const]
    exact withDensity_mono (Eventually.of_forall fun _ => weight_bound _ _ _ _)
  apply Measure.ext_of_singleton
  intro y
  rw [fibre mf,section_mass mf e,Measure.restrict_apply (measurableSet_singleton y)]
  by_cases hy : y ∈ D
  · have nz : ξ (row B y) ≠ 0 := by
      intro z
      have h := hy.2
      norm_num [Measure.real,z] at h
    have s : {y} ∩ D = {y} := inter_eq_self_of_subset_left (singleton_subset_iff.mpr hy)
    change weight ξ D B y * _ = α ({y} ∩ D)
    rw [s,weight,if_pos hy,mul_left_comm,ENNReal.inv_mul_cancel nz (measure_ne_top _ _),mul_one]
  have s : {y} ∩ D = ∅ := Set.eq_empty_of_forall_notMem fun z hz =>
    hy ((show z = y from hz.1) ▸ hz.2)
  change weight ξ D B y * _ = α ({y} ∩ D)
  rw [s,weight,if_neg hy,zero_mul,measure_empty]
end Mission
end CutOverlaps.History.Junction
end

/-! The retained target has its original law after conditioning. Both domination constants hold for the same experiment. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Collect
variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ ν : Measure X} {α : Measure Y} {ξ : Measure Z} {ε ζ : ℝ}

structure Selection (μ : Measure X) (F : X → Y × Z) (A : Set X)
    (α : Measure Y) (ξ : Measure Z) (G : Set Y) (ε ζ : ℝ) where
  B : Set (Y × Z)
  measured : MeasurableSet B
  cost : (α.prod ξ).real Bᶜ ≤ 2*ε
  ρ : Measure X
  finite : IsFiniteMeasure ρ
  orig : ρ ≤ (2:ℝ≥0∞) • μ.restrict A
  aux : ρ.map F = (α.prod ξ).restrict B
  posterior : ∃ r : Y × Z → ℝ≥0∞, Measurable r ∧
    ρ = ((2:ℝ≥0∞) • μ.restrict A).withDensity (r ∘ F)
  high : 1-ζ ≤ α.real (kept ξ G B)
  q : Measure X
  prob : IsProbabilityMeasure q
  mixture : ENNReal.ofReal (α.real (kept ξ G B)) • q =
    ρ.withDensity (fun x => weight ξ (kept ξ G B) B (F x).1)
  target : (ENNReal.ofReal (α.real (kept ξ G B)) • q).map (Prod.fst ∘ F) =
    α.restrict (kept ξ G B)
  twice : ENNReal.ofReal (α.real (kept ξ G B)) • q ≤ (2:ℝ≥0∞) • ρ
  domination : ENNReal.ofReal (α.real (kept ξ G B)) • q ≤ (4:ℝ≥0∞) • μ

theorem choose [IsProbabilityMeasure μ] [IsProbabilityMeasure α] [IsProbabilityMeasure ξ]
    [Countable Y] [MeasurableSingletonClass Y] {F : X → Y × Z} {A : Set X} {G : Set Y}
    (mf : Measurable F) (fit : Excess (α.prod ξ) ((μ.restrict A).map F) ε)
    (miss : α.real Gᶜ + 4*ε ≤ ζ) (small : ζ ≤ 1/2) :
    Nonempty (Selection μ F A α ξ G ε ζ) := by
  obtain ⟨B,m,le,low⟩ := region fit
  obtain ⟨ρ,i,h,e,p⟩ := lift mf le
  let D := kept ξ G B
  let σ := ρ.withDensity (fun x => weight ξ D B (F x).1)
  have high : 1-ζ ≤ α.real D := by
    have bad := kept_high m low (le_refl (α.real Gᶜ))
    change α.real Dᶜ ≤ _ at bad
    rw [measureReal_compl (Layer.measurable D),probReal_univ] at bad
    linarith only [bad,miss]
  obtain ⟨twice,target⟩ := exact_weight mf e G
  have dom : σ ≤ (4:ℝ≥0∞) • μ := by
    apply twice.trans
    calc
      _ ≤ (2:ℝ≥0∞) • ((2:ℝ≥0∞) • μ.restrict A) := by
        apply Measure.le_iff.mpr
        intro s _
        rw [Measure.smul_apply,Measure.smul_apply]
        exact mul_le_mul_of_nonneg_left (h s) (zero_le _)
      _ = (4:ℝ≥0∞) • μ.restrict A := by rw [smul_smul]; norm_num
      _ ≤ _ := by
        apply Measure.le_iff.mpr
        intro s _
        rw [Measure.smul_apply,Measure.smul_apply]
        exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) (zero_le _)
  letI : IsFiniteMeasure ((4:ℝ≥0∞) • μ) := ⟨by simp⟩
  letI := isFiniteMeasure_of_le _ dom
  have mass : σ.real univ = α.real D := by
    have eq := congrArg (fun q : Measure Y => q.real univ) target
    change (σ.map (Prod.fst ∘ F)).real univ = (α.restrict D).real univ at eq
    rwa [map_measureReal_apply (measurable_fst.comp mf) MeasurableSet.univ,
      preimage_univ,measureReal_restrict_apply_univ] at eq
  obtain ⟨q,hq,eq⟩ := scale (ρ:=σ) (by linarith only [small,high,mass])
  rw [mass] at eq
  refine ⟨B,m,low,ρ,i,h,e,p,high,q,hq,eq,?_,?_,?_⟩
  · rw [eq]
    exact target
  · rw [eq]
    exact twice
  rw [eq]
  exact dom
end Mission
end CutOverlaps.History.Junction
end

/-! The fourth piece in both laws is the full future, including when computing the posterior of a connecting word. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

abbrev Tail (A : Type*) (g : ℕ) := Word A g × Word A g × Stream A
abbrev Pieces (A : Type*) (n g : ℕ) := Word A n × Tail A g

def pieces (n b g : ℕ) : Path A → Pieces A n g :=
  step n b (step g b (step g b future))

theorem pieces_m (n b g : ℕ) : Measurable (pieces (A:=A) n b g) :=
  step_m (step_m (step_m future_m _ _) _ _) _ _

def prior (p : Law A) (ν : Measure (Word A g)) :=
  (source p g).prod (ν.prod (p.μ.map future))

instance prior_prob (p : Law A) (ν : Measure (Word A g)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (prior p ν) := by
  letI := Measure.isProbabilityMeasure_map (μ:=p.μ) future_m.aemeasurable
  unfold prior
  infer_instance

theorem four (gap : Gap p b ε) (n g : ℕ) :
    Excess ((source p n).prod (prior p (source p g))) (p.μ.map (pieces n b g)) (3*ε) := by
  rw [show 3*ε = ε+ε+ε by ring]
  letI := Measure.isProbabilityMeasure_map (μ:=p.μ) future_m.aemeasurable
  have c : Causal (future (A:=A)) := fun _ _ h => h
  exact Collect.extend gap (step_m (step_m future_m g b) g b)
    (causal_step (causal_step c g b) g b)
    (Collect.extend gap (step_m future_m g b) (causal_step c g b)
      (split_off gap future_m c g) g) n

theorem fit [IsProbabilityMeasure ν] {T : Set (Path A)} (gap : Gap p b ε)
    (close : Whirl.Close (source p g) ν ε) (mt : MeasurableSet T)
    (high : p.μ.real Tᶜ ≤ 4 * ε) (n : ℕ) :
    Excess ((source p n).prod (prior p ν)) ((p.μ.restrict T).map (pieces n b g)) (8*ε) := by
  have h : Excess ν (source p g) ε := by
    intro U _
    linarith only [(abs_le.mp (close U)).2]
  letI := Measure.isProbabilityMeasure_map (μ:=p.μ) future_m.aemeasurable
  have a : Excess ((source p n).prod (prior p ν))
      ((source p n).prod (prior p (source p g))) ε :=
    (product _ h).prod.prod
  rw [show 8*ε = ε+3*ε+4*ε by ring]
  exact (a.trans (four gap n g)).trans (lose (pieces_m _ _ _) mt high)
end Mission
end CutOverlaps.History.Junction
end

/-! The four-piece comparison pushes forward to the coded point without changing any of the words. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

def code (S : Similarities A E) : Stream A → E := S.Y ∘ Bridge.rightPad

theorem code_m (S : Similarities A E) : Measurable (code S) :=
  S.measurable.comp Bridge.rightPad_m

theorem code_eq (S : Similarities A E) (x : Path A) : code S (future x) = S.Y x := by
  apply S.causal
  funext i
  rw [future_at,future_at,Bridge.rightPad_future _ _ (by omega)]

def replace {X Y Z : Type*} (f : Y → Z) (z : X × Y) := (z.1,f z.2)

theorem replace_m {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {f : Y → Z} (m : Measurable f) : Measurable (replace (X:=X) f) :=
  measurable_fst.prodMk (m.comp measurable_snd)

def finish (S : Similarities A E) (n g : ℕ) : Pieces A n g → Collect.Data A E n g :=
  replace (replace (replace (code S)))

theorem projected [IsProbabilityMeasure ν] {ρ : Measure (Path A)}
    (sub : ρ.map (pieces n b g) ≤ (source p n).prod (prior p ν)) (S : Similarities A E) :
    ρ.map (data S n b g) ≤ (source p n).prod (trial p S ν) := by
  have m : Measurable (finish S n g) :=
    replace_m (replace_m (replace_m (code_m S)))
  have eq : finish S n g ∘ pieces n b g = data S n b g := by
    funext x
    simp only [finish,replace,Function.comp_apply,pieces,data,step,code_eq]
  have le := Measure.map_mono sub m
  rw [Measure.map_map m (pieces_m n b g),eq] at le
  have past := Measure.isProbabilityMeasure_map (μ:=p.μ) future_m.aemeasurable
  have f : ((source p n).prod (prior p ν)).map (finish S n g) =
      (source p n).prod (trial p S ν) := by
    have push1 := push_pair (μ:=ν) (α:=p.μ.map future) (code_m S)
    rw [Measure.map_map (code_m S) future_m, show code S ∘ future = S.Y from funext (code_eq S)] at push1
    have push2 := push_pair (μ:=source p g) (α:=ν.prod (p.μ.map future)) (replace_m (code_m S))
    have push3 := push_pair (μ:=source p n) (α:=prior p ν) (replace_m (replace_m (code_m S)))
    exact push3.trans (congrArg ((source p n).prod) (push2.trans
      (congrArg ((source p g).prod) push1)))
  exact le.trans_eq f
end Mission
end CutOverlaps.History.Junction
end

/-! Probability of each retained word and the cost of restoring the bridges. The same law will be used for all scales. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable {M : Finset (List A)}
    {G : Set (Word A n)}

abbrev Experiment (p : Law A) (S : Similarities A E) (b : ℕ) (ν : Measure (Word A g))
    (M : Finset (List A)) (C ζ ε : ℝ) (G : Set (Word A n)) :=
  Selection p.μ (pieces n b g) (gate S b g C M n) (source p n) (prior p ν) G ε ζ

namespace Experiment
variable (x : Experiment p S b ν M C ζ ε G)

def targets := kept (prior p ν) G x.B

def scaleMass := (source p n).real x.targets

def weighted := ENNReal.ofReal x.scaleMass • x.q

theorem sub : x.targets ⊆ G := fun _ h => h.1

theorem chosen : 1-ζ ≤ x.scaleMass := x.high

theorem law : x.weighted.map (block 0 n) = (source p n).restrict x.targets := x.target

theorem mass [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure ν] {v : Word A n} (hv : v ∈ x.targets) :
    x.weighted.real {z | block 0 n z = v} = Bridge.mass p v := by
  have h := congrArg (fun q : Measure (Word A n) => q.real {v}) x.law
  change (x.weighted.map (block 0 n)).real {v} = ((source p n).restrict x.targets).real {v} at h
  rw [map_measureReal_apply (measurable_block _ _) (measurableSet_singleton _),
      measureReal_restrict_apply (measurableSet_singleton _),
      inter_eq_self_of_subset_left (singleton_subset_iff.mpr hv),source,
      map_measureReal_apply (measurable_block _ _) (measurableSet_singleton _)] at h
  exact h

theorem raw [IsProbabilityMeasure ν] : Raw p S n b ν 1 x.ρ := by
  have sub : x.ρ.map (pieces n b g) ≤ (source p n).prod (prior p ν) :=
    x.aux.trans_le Measure.restrict_le_self
  refine ⟨x.orig.trans ?_, projected sub S,?_⟩
  · refine Measure.le_iff.mpr fun T _ => ?_
    rw [Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul' (by norm_num) (Measure.restrict_le_self T)
  exact le_trans (by norm_num : (1:ℝ)-48*1 ≤ 0) measureReal_nonneg

end Experiment
end Mission
end CutOverlaps.History.Junction
end

/-! Tests are charged to the fixed list of connecting triples, with factor two and no lower bound on a connection probability. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)} [IsProbabilityMeasure ν]

namespace Experiment
variable (x : Experiment p S b ν M C ζ ε G)
include x

omit [IsProbabilityMeasure ν] in
theorem live : ∀ᵐ y ∂x.ρ, y ∈ gate S b g C M n := by
  have h : ∀ᵐ y ∂p.μ.restrict (gate S b g C M n), y ∈ gate S b g C M n :=
    ae_restrict_mem gate_m
  apply ae_mono x.orig
  exact (Measure.ae_ennreal_smul_measure_iff (by norm_num : (2:ℝ≥0∞) ≠ 0)).mpr h

variable [FiniteDimensional ℝ E] [BorelSpace E]
    {U : Set (Signal.SeenPoint A E)} {r : ℝ}

theorem charge (v : Word A n) (W : Submodule ℝ E)
    (hj : off C (Collect.span b g) ≤ j) (m : Signal.readable U)
    (test : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q U ≤ r) :
    x.weighted.real ({y | block 0 n y = v} ∩ (Collect.observed S W n (Collect.span b g) ⁻¹' U)) ≤
      testRate M r * Bridge.mass p v := by
  haveI := x.finite
  letI : IsFiniteMeasure ((2:ℝ≥0∞) • x.ρ) := ⟨by simp; finiteness⟩
  apply (real_le x.twice _).trans
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofNat]
  have f := pay x.raw v W hj m test
  rw [←measureReal_restrict_apply' (show MeasurableSet (gate S b g C M n) from gate_m),
    Measure.restrict_eq_self_of_ae_mem x.live] at f
  unfold testRate
  linarith only [f]

end Experiment
end Mission
end CutOverlaps.History.Junction
end

/-! Conditional probabilities refer to actual observation events under the normalized experiment. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)} [IsProbabilityMeasure ν]

namespace Experiment
variable (x : Experiment p S b ν M C ζ ε G)

def fibreOf (v : Word A n) := {y : Path A | block 0 n y = v}

def given (x : Experiment p S b ν M C ζ ε G) (v : Word A n) (T : Set (Path A)) :=
  x.q.real (fibreOf v ∩ T) / x.q.real (fibreOf v)

variable {v : Word A n} {T : Set (Path A)}

omit [Countable A] [MeasurableSingletonClass A] [IsProbabilityMeasure ν] in
theorem weighted_real (T : Set (Path A)) :
    x.weighted.real T = x.scaleMass * x.q.real T := by
  rw [weighted,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal
    (show 0 ≤ x.scaleMass from measureReal_nonneg)]

theorem positive (hv : v ∈ x.targets) (pv : 0 < Bridge.mass p v) :
    0 < x.q.real (fibreOf v) := by
  have e : x.weighted.real (fibreOf v) = _ := x.mass hv
  rw [x.weighted_real] at e
  apply lt_of_le_of_ne measureReal_nonneg
  intro h
  rw [←h,mul_zero] at e
  exact pv.ne e

theorem from_weight (hv : v ∈ x.targets) (pv : 0 < Bridge.mass p v) (T : Set (Path A)) :
    x.given v T = x.weighted.real (fibreOf v ∩ T) / Bridge.mass p v := by
  have e : x.weighted.real (fibreOf v) = _ := x.mass hv
  rw [x.weighted_real] at e
  have ne : x.scaleMass ≠ 0 := fun h => pv.ne (by rw [←e,h,zero_mul])
  rw [given,x.weighted_real,←e,mul_div_mul_left _ _ ne]

theorem complement (hv : v ∈ x.targets) (pv : 0 < Bridge.mass p v) (m : MeasurableSet T) :
    x.given v T + x.given v Tᶜ = 1 := by
  haveI := x.prob
  have h : x.q.real (fibreOf v ∩ T) + x.q.real (fibreOf v ∩ Tᶜ) =
      x.q.real (fibreOf v) := measureReal_inter_add_diff m
  rw [given,given,←add_div,h,div_self (x.positive hv pv).ne']

end Experiment
end Mission
end CutOverlaps.History.Junction
end

/-! A successful test of the independent pieces is a successful test under every member of the packet. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction
namespace Mission
open Similarities Flight Collect Layer
variable {A : Type*} [MeasurableSpace A] {p : Law A} {n b g j : ℕ}
    {ε ζ C : ℝ} {ν : Measure (Word A g)}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] {M : Finset (List A)}
    {G : Set (Word A n)} [IsProbabilityMeasure ν]

open CutOverlaps.Dictionary CutOverlaps.Dictionary.Transfer
open CutOverlaps.Dictionary.MetricCode
variable [FiniteDimensional ℝ E] [BorelSpace E]
    {K : Type*} [Fintype K] {e : E ≃ₗᵢ[ℝ] Space K} {o : E}
    {τ r c : ℝ} {h : ℕ}

namespace Experiment
variable (x : Experiment p S b ν M C ζ ε G)
    {v : Word A n} {U : Set (Signal.SeenPoint A E)}

theorem bound (hv : v ∈ x.targets) (pv : 0 < Bridge.mass p v)
    (hj : off C (Collect.span b g) ≤ j) (m : Signal.readable U)
    (test : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q U ≤ r) :
    x.given v (Collect.observed S W n (Collect.span b g) ⁻¹' U) ≤ testRate M r := by
  rw [x.from_weight hv pv,div_le_iff₀ pv]
  exact x.charge _ _ hj m test

theorem hit (hv : v ∈ x.targets) (pv : 0 < Bridge.mass p v)
    (hj : off C (Collect.span b g) ≤ j) (m : Signal.readable U)
    (t : testRate M r ≤ 1/2)
    (test : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q Uᶜ ≤ r) :
    1/2 ≤ x.given v (Collect.observed S W n (Collect.span b g) ⁻¹' U) := by
  have f := x.bound (U:=Uᶜ) hv pv hj (fun l => (m l).compl) test
  rw [preimage_compl] at f
  have a := x.complement hv pv (Panel.allowed m S W n (Collect.span b g)).1
  linarith only [f,a,t]

theorem miss (hv : v ∈ x.targets) (pv : 0 < Bridge.mass p v)
    (hj : off C (Collect.span b g) ≤ j) (m : Signal.readable U)
    (t : testRate M r ≤ 1/2)
    (test : ∀ q ∈ box M, Signal.fee p ν S W j (List.ofFn v) q U ≤ r * Real.exp c) :
    x.given v (Collect.observed S W n (Collect.span b g) ⁻¹' U) ≤ Real.exp c := by
  refine (x.bound hv pv hj m test).trans ?_
  rw [testRate,←mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (t.trans (by norm_num))

end Experiment
end Mission
end CutOverlaps.History.Junction
end
