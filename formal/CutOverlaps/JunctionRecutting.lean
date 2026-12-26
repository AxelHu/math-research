import CutOverlaps.JunctionCodings
import CutOverlaps.JunctionMoments
import CutOverlaps.JunctionSampling

/-! An observed two-site window of an iid tape. Independence holds for arbitrary
sets of sites separated by one unused site, including infinite sets. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

/-- The site sets may interlace. -/
def OneDependent {Y : Type*} [MeasurableSpace Y] (p : Law Y) :=
  ∀ I J : Set ℤ, (∀ i ∈ I, ∀ j ∈ J, i+1 < j ∨ j+1 < i) →
    IndepFun I.restrict J.restrict p.μ

variable {X G Y : Type*}

namespace Window
variable (q : X → G) (L : X → G → Y)

def showTape (x : Path X) : Path Y := fun i => L (x i) (q (x (i+1)))

def recut (z : Path X × G) : Path Y :=
  fun i => L (z.1 i) (if i+1 = 0 then z.2 else q (z.1 (i+1)))

theorem restore (x : Path X) : recut q L (x,q (x 0)) = showTape q L x := by
  funext i
  unfold recut showTape
  by_cases e : i+1 = 0 <;> simp [e]

theorem across (z : Path X × Path X) (a : X) :
    recut q L (splice 0 z,q a) = splice 0
      (showTape q L (Function.update z.1 0 a),showTape q L z.2) := by
  funext i
  by_cases h : i < 0
  · by_cases e : i+1 = 0
    · simp only [recut,splice,showTape,e,if_pos h,Function.update_of_ne h.ne,↓reduceIte]
      rw [show Function.update z.1 0 a (i+1) = a by rw [e,Function.update_self]]
    simp [recut,splice,showTape,h,e,h.ne,show i+1 < 0 by omega]
  simp [recut,splice,showTape,h,show ¬ i+1 < 0 by omega,show i+1 ≠ 0 by omega]

theorem shift_eq : Function.Semiconj (showTape q L) (shift 1) (shift 1) := by
  intro x
  funext i
  simp [shift,showTape,add_comm]

variable [MeasurableSpace X] [MeasurableSpace Y] [Countable X] [MeasurableSingletonClass X]

theorem read_m : Measurable (showTape q L) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_of_countable (fun z : X × X => L z.1 (q z.2))).comp
       ((measurable_pi_apply (X := fun _ : ℤ => X) i).prodMk (measurable_pi_apply (X := fun _ : ℤ => X) (i+1)))

section
variable [MeasurableSpace G] [Countable G] [MeasurableSingletonClass G]

theorem recut_m : Measurable (recut q L) := by
  apply measurable_pi_iff.mpr
  intro i
  by_cases h : i+1 = 0
  · simp only [recut,if_pos h]
    exact (measurable_of_countable (Function.uncurry L)).comp
      (((measurable_pi_apply (X := fun _ : ℤ => X) i).comp (measurable_fst (β := G))).prodMk measurable_snd)
  simp only [recut,if_neg h]
  exact (measurable_pi_apply i).comp ((read_m q L).comp measurable_fst)

end

variable (ν : Measure X) [IsProbabilityMeasure ν]

def observed := (Line.independent ν).map (showTape q L)

omit [IsProbabilityMeasure ν] in
theorem read_mp : MeasurePreserving (showTape q L) (Line.independent ν) (observed q L ν) :=
  ⟨read_m q L,rfl⟩

instance observed_prob : IsProbabilityMeasure (observed q L ν) :=
  Measure.isProbabilityMeasure_map (read_m q L).aemeasurable

theorem ergodic : Ergodic (shift 1) (observed q L ν) :=
  (read_mp q L ν).ergodic_of_ergodic_semiconj
    ((Line.bernoulli ν).ergodic one_ne_zero) (measurable_shift _) (shift_eq q L)

theorem one (I J : Set ℤ) (h : ∀ i ∈ I, ∀ j ∈ J, i+1 < j ∨ j+1 < i) :
    IndepFun I.restrict J.restrict (observed q L ν) := by
  let U : Set ℤ := {j | j ∈ J ∨ j-1 ∈ J}
  let f : Path Y → (I → Y) × (J → Y) := fun x => (I.restrict x,J.restrict x)
  have m : Measurable f := I.measurable_restrict.prodMk J.measurable_restrict
  have step : f ∘ showTape q L ∘ Refresh.merge U =
      Prod.map (I.restrict ∘ showTape q L) (J.restrict ∘ showTape q L) := by
    funext z
    apply Prod.ext
    · funext i
      have a : (i:ℤ) ∉ U := by
        rintro (b|b)
        · have := h i i.property i b
          omega
        have := h i i.property _ b
        omega
      have b : (i:ℤ)+1 ∉ U := by
        rintro (b|b)
        · have := h i i.property _ b
          omega
        have := h i i.property _ b
        omega
      exact congrArg₂ L (if_neg a) (congrArg q (if_neg b))
    funext j
    have a : (j:ℤ) ∈ U := Or.inl j.property
    have b : (j:ℤ)+1 ∈ U := Or.inr (by simp)
    exact congrArg₂ L (if_pos a) (congrArg q (if_pos b))
  have z := ((MeasurePreserving.mk I.measurable_restrict rfl).comp (read_mp q L ν)).prod
    ((MeasurePreserving.mk J.measurable_restrict rfl).comp (read_mp q L ν))
  apply (indepFun_iff_map_prod_eq_prod_map_map I.measurable_restrict.aemeasurable
    J.measurable_restrict.aemeasurable).mpr
  have r := (read_mp q L ν).comp (Refresh.merged ν U)
  change (observed q L ν).map f = _
  conv_lhs => rw [←r.map_eq,Measure.map_map m r.measurable,step]
  exact z.map_eq

end Window
end CutOverlaps.History.Junction.Sharp
end

/-! At a cut only one hidden state is shared. Independent recutting therefore
amounts to resampling that one state on the left. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {X G Y : Type*} [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace Y]

namespace Window
variable (q : X → G) (L : X → G → Y)
variable [Countable X] [Countable G] [MeasurableSingletonClass X] [MeasurableSingletonClass G]
variable (ν : Measure X) [IsProbabilityMeasure ν]
variable {π : Measure G} [IsProbabilityMeasure π]

omit [IsProbabilityMeasure π] in
theorem joint_mp (hq : MeasurePreserving q ν π) :
    MeasurePreserving (recut q L) ((Line.independent ν).prod π) (joint (observed q L ν) 0) := by
  let ρ := Line.independent ν
  have cut : MeasurePreserving (splice 0) (ρ.prod ρ) ρ :=
    ⟨measurable_splice _,Line.independent_splice _ _⟩
  have left := Refresh.left (Refresh.update ν 0) ρ
  have read := read_mp q L ν
  have pair := (read.prod read).comp left
  have eq : (recut q L) ∘ Prod.map (splice 0) q = (splice 0) ∘
      Prod.map (showTape q L) (showTape q L) ∘
        (fun z : (Path X × Path X) × X => (Function.update z.1.1 0 z.2,z.1.2)) := by
    funext z
    exact across q L z.1 z.2
  refine ⟨recut_m _ _,?_⟩
  rw [←(cut.prod hq).map_eq,Measure.map_map (recut_m _ _) (cut.prod hq).measurable,eq,
    ←Measure.map_map (measurable_splice 0) pair.measurable,pair.map_eq]
  rfl

theorem domination (hq : MeasurePreserving q ν π) {c : ℝ} (pc : 0 ≤ c)
    (lower : ∀ i, 1 ≤ c * π.real {i}) :
    observed q L ν ≤ ENNReal.ofReal c • joint (observed q L ν) 0 := by
  apply Measure.le_iff.mpr
  intro S hS
  have m := recut_m q L
  have v := read_m q L
  rw [Measure.smul_apply,smul_eq_mul,←(joint_mp q L ν hq).map_eq,
    Measure.map_apply m hS,Measure.prod_apply (m hS),
    ←lintegral_const_mul _ (measurable_measure_prodMk_left (m hS))]
  conv_lhs =>
    rw [observed,Measure.map_apply v hS,←lintegral_indicator_one (v hS)]
  apply lintegral_mono
  intro x
  by_cases b : showTape q L x ∈ S
  · rw [Set.indicator_of_mem (show x ∈ showTape q L ⁻¹' S from b)]
    have le : {q (x 0)} ⊆ (Prod.mk x) ⁻¹' (recut q L ⁻¹' S) := by
      intro i hi
      change i = _ at hi
      subst i
      change recut q L (x,q (x 0)) ∈ S
      rwa [restore]
    have z := ENNReal.ofReal_le_ofReal (lower (q (x 0)))
    rw [ENNReal.ofReal_one,ENNReal.ofReal_mul pc,measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at z
    exact z.trans (mul_le_mul_right (measure_mono le) _)
  rw [Set.indicator_of_notMem (show x ∉ showTape q L ⁻¹' S from b)]
  exact bot_le

def law (hq : MeasurePreserving q ν π) {c : ℝ} (pc : 0 ≤ c)
    (lower : ∀ i, 1 ≤ c * π.real {i}) : Law Y where
  μ := observed q L ν
  prob := observed_prob _ _ _
  erg := ergodic _ _ _
  ac := by
    intro S hS
    have h := Measure.le_iff'.mp (domination q L ν hq pc lower) S
    simpa only [Measure.smul_apply,hS,smul_zero,nonpos_iff_eq_zero] using h

theorem dependent (hq : MeasurePreserving q ν π) {c : ℝ} (pc : 0 ≤ c)
    (lower : ∀ i, 1 ≤ c * π.real {i}) : OneDependent (law q L ν hq pc lower) :=
  one q L ν

end Window
end CutOverlaps.History.Junction.Sharp
end

/-! Full-support state distributions, with independent parameters for the
concentration of the hidden state and the error in reporting it. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

attribute [local instance] Digit.flat_prob
variable {q c B : ℕ} [NeZero q] [NeZero c]

structure Weight where
  val : ℝ
  pos : 0 < val
  le : val ≤ 1

namespace Weight

def uniform : Weight := ⟨1,one_pos,le_rfl⟩

def rare (n : ℕ) : Weight :=
  ⟨((n:ℝ)+1)⁻¹,by positivity,by
    rw [inv_le_one₀ (by positivity : 0 < (n:ℝ)+1)]
    simp⟩

theorem rare_limit : Tendsto (fun n => (rare n).val) atTop (𝓝 0) :=
  by simpa only [rare,one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

variable (a : Weight)

def pick (q : ℕ) [NeZero q] : Measure (Fin q) :=
  ENNReal.ofReal (1-a.val) • Measure.dirac 0 + ENNReal.ofReal a.val • Digit.flat q

instance prob : IsProbabilityMeasure (a.pick q) := by
  constructor
  rw [pick,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,measure_univ,measure_univ,
    smul_eq_mul,smul_eq_mul,mul_one,mul_one,
    ←ENNReal.ofReal_add (sub_nonneg.mpr a.le) a.pos.le,sub_add_cancel,ENNReal.ofReal_one]

omit [NeZero q] in
theorem rate (i : Fin q) : (Digit.flat q).real {i} = (q:ℝ)⁻¹ := by
  rw [measureReal_def,Digit.single,one_div,ENNReal.toReal_inv,ENNReal.toReal_natCast]

theorem mass (i : Fin q) :
    (a.pick q).real {i} = (1-a.val) * (Measure.dirac (0:Fin q)).real {i} + a.val * (q:ℝ)⁻¹ := by
  rw [pick,measureReal_add_apply (by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    measureReal_ennreal_smul_apply,measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal (sub_nonneg.mpr a.le),ENNReal.toReal_ofReal a.pos.le,rate]

theorem positive (i : Fin q) : 0 < (a.pick q).real {i} := by
  rw [a.mass]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr a.le) measureReal_nonneg)
    (mul_pos a.pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))))

theorem lower (i : Fin q) : 1 ≤ ((q:ℝ)/a.val) * (a.pick q).real {i} := by
  rw [a.mass]
  have ap := a.pos
  have pq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  calc
    1 = ((q:ℝ)/a.val) * (a.val * (q:ℝ)⁻¹) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr a.le) measureReal_nonneg)) (by positivity)

theorem at_zero : (a.pick q).real {0} = 1-a.val + a.val * (q:ℝ)⁻¹ := by
  rw [a.mass,measureReal_def (μ := Measure.dirac _),Measure.dirac_apply_of_mem (mem_singleton 0),
    ENNReal.toReal_one,mul_one]

theorem heavy : (q:ℝ)⁻¹ ≤ (a.pick q).real {0} := by
  have hq : 1 ≤ (q:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have b := mul_nonneg (sub_nonneg.mpr a.le)
    (sub_nonneg.mpr ((inv_le_one₀ (by positivity : (0:ℝ) < q)).mpr hq))
  rw [a.at_zero]
  linarith only [b]

theorem rare_error : (a.pick q).real {0}ᶜ ≤ a.val := by
  rw [measureReal_compl (measurableSet_singleton _),probReal_univ,a.at_zero]
  linarith only [mul_nonneg a.pos.le (by positivity : 0 ≤ (q:ℝ)⁻¹)]

end Weight
end CutOverlaps.History.Junction.Sharp
end

/-! The hidden tape and the digits can be sampled independently. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]

def zipper (z : Path X × Path Y) : Path (X × Y) := fun i => (z.1 i,z.2 i)

theorem zip_mp (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MeasurePreserving zipper ((Line.independent μ).prod (Line.independent ν))
      (Line.independent (μ.prod ν)) := by
  have m : Measurable (zipper : Path X × Path Y → _) :=
    measurable_pi_iff.mpr fun i =>
      ((measurable_pi_apply (X := fun _ : ℤ => X) i).comp measurable_fst).prodMk
      ((measurable_pi_apply (X := fun _ : ℤ => Y) i).comp measurable_snd)
  refine ⟨m,?_⟩
  refine ((Measure.isProjectiveLimit_infinitePi (fun _ : ℤ => μ.prod ν)).unique ?_).symm
  intro I
  apply Measure.ext_of_singleton
  intro v
  have pre : zipper ⁻¹' (I.restrict ⁻¹' {v}) =
      ((I.restrict (π := fun _ => X)) ⁻¹' {fun i => (v i).1}) ×ˢ ((I.restrict (π := fun _ => Y)) ⁻¹' {fun i => (v i).2}) := by
    ext z
    change I.restrict (zipper z) = v ↔ I.restrict z.1 = _ ∧ I.restrict z.2 = _
    constructor
    · intro h
      exact ⟨funext (fun i => congrArg Prod.fst (congrFun h i)),
        funext (fun i => congrArg Prod.snd (congrFun h i))⟩
    rintro ⟨a,b⟩
    exact funext (fun i => Prod.ext (congrFun a i) (congrFun b i))
  rw [Measure.map_apply I.measurable_restrict (measurableSet_singleton _),
    Measure.map_apply m (I.measurable_restrict (measurableSet_singleton _)),pre,
    Measure.prod_prod,←Measure.map_apply I.measurable_restrict (measurableSet_singleton _),
    ←Measure.map_apply I.measurable_restrict (measurableSet_singleton _),Line.independent,
    Line.independent,Measure.infinitePi_map_restrict,Measure.infinitePi_map_restrict,
    Measure.pi_singleton,Measure.pi_singleton,Measure.pi_singleton,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Measure.prod_prod,singleton_prod_singleton]

end CutOverlaps.History.Junction.Sharp
end

/-! In the coupling of the actual and recut words, failure requires at least
one of two copies of the shared state to miss a chosen atom. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem preReal {μ : Measure X} {ν : Measure Y} {f : X → Y} (mp : MeasurePreserving f μ ν)
    {S : Set Y} (m : MeasurableSet S) : μ.real (f ⁻¹' S) = ν.real S := by
  rw [measureReal_def,←Measure.map_apply mp.measurable m,mp.map_eq,measureReal_def]

variable {G : Type*} [MeasurableSpace G]
namespace Window
variable (q : X → G) (L : X → G → Y)
variable [Countable X] [Countable G] [MeasurableSingletonClass X] [MeasurableSingletonClass G]
variable (ν : Measure X) [IsProbabilityMeasure ν]
variable {π : Measure G} [IsProbabilityMeasure π]

theorem variation (hq : MeasurePreserving q ν π) (a : G) {w : ℝ}
    (small : π.real {a}ᶜ ≤ w) (S : Set (Path Y)) (hS : MeasurableSet S) :
    (observed q L ν).real S ≤ (joint (observed q L ν) 0).real S + 2*w := by
  let ρ := Line.independent ν
  let M := ρ.prod π
  have fst : MeasurePreserving Prod.fst M ρ := measurePreserving_fst
  have snd : MeasurePreserving Prod.snd M π := measurePreserving_snd
  have site : MeasurePreserving (fun x : Path X => x 0) ρ ν :=
    ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ 0⟩
  let A := showTape q L ∘ (Prod.fst : Path X × G → _)
  let B := q ∘ (fun x : Path X => x 0) ∘ (Prod.fst : Path X × G → _)
  have mA : MeasurePreserving A M (observed q L ν) := (read_mp q L ν).comp fst
  have mB : MeasurePreserving B M π := hq.comp (site.comp fst)
  have sub : A ⁻¹' S ⊆ (recut q L ⁻¹' S) ∪ ((B ⁻¹' {a}ᶜ) ∪ (Prod.snd ⁻¹' {a}ᶜ)) := by
    rintro ⟨x,t⟩ h
    by_cases hit : q (x 0) = a
    · by_cases good : t = a
      · left
        change recut q L (x,t) ∈ S
        rw [good,←hit,restore]
        exact h
      exact Or.inr (Or.inr good)
    exact Or.inr (Or.inl hit)
  have t : M.real (A ⁻¹' S) ≤ M.real (recut q L ⁻¹' S) +
      (M.real (B ⁻¹' {a}ᶜ) + M.real (Prod.snd ⁻¹' {a}ᶜ)) :=
    (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      (add_le_add_right (measureReal_union_le _ _) _))
  rw [preReal mA hS,preReal (joint_mp q L ν hq) hS,
    preReal mB (measurableSet_singleton a).compl,
    preReal snd (measurableSet_singleton a).compl] at t
  linarith only [small,t]

end Window
end CutOverlaps.History.Junction.Sharp
end

/-! The visible letters are the state increment, the possibly erroneous
state report, the axis index and the independent scalar digit. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

abbrev Hint (q c : ℕ) := Fin q × Fin q × Fin c

abbrev Mark (q c B : ℕ) := Hint q c × Fin (B+1)

attribute [local instance] Digit.flat_prob

section
variable {q c B : ℕ} [NeZero q]
def state (u : Mark q c B) := u.1.1

def letter (u : Mark q c B) (s : Fin q) : Mark q c B :=
  ((u.1.1-s,u.1.1+u.1.2.1,u.1.2.2),u.2)

abbrev visible : Path (Mark q c B) → Path (Mark q c B) := Window.showTape state letter
end

variable (q c B : ℕ) [NeZero q] [NeZero c] (a b : Weight)

def hidden : Measure (Hint q c) := (a.pick q).prod ((b.pick q).prod (Digit.flat c))

instance hidden_prob : IsProbabilityMeasure (hidden q c a b) := by unfold hidden; infer_instance

def site : Measure (Mark q c B) := (hidden q c a b).prod (Digit.flat (B+1))

instance site_prob : IsProbabilityMeasure (site q c B a b) := by unfold site; infer_instance

theorem state_mp : MeasurePreserving state (site q c B a b) (a.pick q) :=
  measurePreserving_fst.comp measurePreserving_fst

def source : Law (Mark q c B) :=
  Window.law state letter (site q c B a b) (state_mp q c B a b)
    (div_nonneg (Nat.cast_nonneg q) a.pos.le) (a.lower (q := q))

theorem one_dependent : OneDependent (source q c B a b) :=
  Window.one state letter (site q c B a b)

theorem dom :
    (source q c B a b).μ ≤ ENNReal.ofReal (q/a.val) • joint (source q c B a b).μ 0 :=
  Window.domination state letter (site q c B a b) (state_mp q c B a b)
    (div_nonneg (Nat.cast_nonneg q) a.pos.le) (a.lower (q := q))

theorem tv (S : Set (Path (Mark q c B))) (hS : MeasurableSet S) :
    (source q c B a b).μ.real S ≤ (joint (source q c B a b).μ 0).real S + 2*a.val :=
  Window.variation state letter (site q c B a b) (state_mp q c B a b) 0
    a.rare_error S hS

theorem visible_mp : MeasurePreserving visible (Line.independent (site q c B a b))
    (source q c B a b).μ := Window.read_mp state letter _

theorem zip_visible :
    MeasurePreserving (visible ∘ zipper)
      ((Line.independent (hidden q c a b)).prod (Ribbon.iid (B+1))) (source q c B a b).μ :=
  (visible_mp q c B a b).comp (zip_mp (hidden q c a b) (Digit.flat (B+1)))

omit [NeZero c] in
theorem hidden_mass (x : Hint q c) :
    (hidden q c a b).real {x} =
      (a.pick q).real {x.1} * ((b.pick q).real {x.2.1} * (c:ℝ)⁻¹) := by
  rcases x with ⟨s,t,j⟩
  rw [hidden,←singleton_prod_singleton,measureReal_prod_prod,←singleton_prod_singleton,
    measureReal_prod_prod,Weight.rate]

omit [NeZero c] in
theorem site_mass (x : Mark q c B) :
    (site q c B a b).real {x} = (hidden q c a b).real {x.1} * ((B:ℝ)+1)⁻¹ := by
  rcases x with ⟨y,d⟩
  rw [site,←singleton_prod_singleton,measureReal_prod_prod,Weight.rate,Nat.cast_add,Nat.cast_one]

theorem site_positive (x : Mark q c B) : 0 < (site q c B a b).real {x} := by
  rw [site_mass,hidden_mass]
  exact mul_pos (mul_pos (a.positive _) (mul_pos (b.positive _)
    (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos c))))) (by positivity)

end CutOverlaps.History.Junction.Sharp
end

/-! The very same concentrating sequence works for all 1 ≤ u < 2.
Both the real moments and the actual extended Lᵘ norms tend to zero. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {A : Type*} [MeasurableSpace A]

def averageError (p : Law A) (u : ℝ) :=
  ∫ x, |Touch.h p x - 1|^u ∂joint p.μ 0

def normError (p : Law A) (u : ℝ) :=
  eLpNorm (fun x => Touch.h p x - 1) (ENNReal.ofReal u) (joint p.μ 0)

variable (q c B : ℕ) [NeZero q] [NeZero c]
abbrev focused (n : ℕ) := source q c B (Weight.rare n) (Weight.rare n)

theorem error_limit {u : ℝ} (lo : 1 ≤ u) (hi : u < 2) :
    Tendsto (fun n => averageError (focused q c B n) u) atTop (𝓝 0) := by
  have pq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have pu : 0 < 2-u := sub_pos.mpr hi
  have lim := (Weight.rare_limit.rpow_const (Or.inr pu.le)).const_mul
    (4 * (q:ℝ)^(u-1))
  rw [Real.zero_rpow pu.ne',mul_zero] at lim
  refine squeeze_zero (fun n => integral_nonneg (fun _ => by positivity)) (fun n => ?_) lim
  let w := Weight.rare n
  exact Touch.difference pq w.pos w.le (dom q c B w w) (tv q c B w w) lo hi

theorem norm_limit {u : ℝ} (lo : 1 ≤ u) (hi : u < 2) :
    Tendsto (fun n => normError (focused q c B n) u) atTop (𝓝 0) := by
  have pu := zero_lt_one.trans_le lo
  have lim := (error_limit q c B lo hi).rpow_const (Or.inr (inv_pos.mpr pu).le)
  rw [Real.zero_rpow (inv_pos.mpr pu).ne'] at lim
  have t := ENNReal.tendsto_ofReal lim
  rw [ENNReal.ofReal_zero] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  let p := focused q c B n
  let w := Weight.rare n
  let f := fun x => Touch.h p x - 1
  have mf : Measurable f :=
    (p.μ.measurable_rnDeriv (joint p.μ 0)).ennreal_toReal.sub measurable_const
  have lp : MemLp f (ENNReal.ofReal u) (joint p.μ 0) := by
    apply MemLp.of_bound mf.aestronglyMeasurable ((q:ℝ)/w.val + 1)
    filter_upwards [Touch.bound (div_nonneg (Nat.cast_nonneg q) w.pos.le)
      (dom q c B w w)] with x hx
    have h : Touch.h p x ≤ (q:ℝ)/w.val := hx
    have nn : 0 ≤ Touch.h p x := ENNReal.toReal_nonneg
    refine (norm_sub_le (Touch.h p x) (1:ℝ)).trans ?_
    rw [norm_one,Real.norm_of_nonneg nn]
    exact add_le_add_left h _
  change ENNReal.ofReal (averageError p u ^ u⁻¹) = eLpNorm f _ _
  rw [lp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr pu).ne'
    ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal pu.le]
  simp only [averageError,Real.norm_eq_abs,f]

end CutOverlaps.History.Junction.Sharp
end

/-! A fixed visible direction survives at a positive fraction of sites
in expectation. Requiring two specific hidden symbols gives a bound
uniform over both the uniform and the concentrating families. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

attribute [local instance] Digit.flat_prob
variable {q c B : ℕ} [NeZero q] [NeZero c]

def divisor (q c : ℕ) := (q*q*c)^2

theorem divisor_pos : 0 < divisor q c :=
  pow_pos (Nat.mul_pos (Nat.mul_pos (NeZero.pos q) (NeZero.pos q)) (NeZero.pos c)) _

namespace Sites
variable (q : ℕ) [NeZero q] (j : Fin c)

def selected (i : ℤ) : Set (Path (Hint q c)) := {x | x 0 = (0,0,j) ∧ x i = (0,0,j)}

omit [NeZero c] in
theorem selected_m (i : ℤ) : MeasurableSet (selected q j i) :=
  ((measurable_pi_apply 0) (measurableSet_singleton _)).inter
    ((measurable_pi_apply i) (measurableSet_singleton _))

variable (a b : Weight)

omit [NeZero c] in
theorem atom :
    ((divisor q c:ℕ):ℝ)⁻¹ ≤ ((hidden q c a b).real {(0,0,j)})^2 := by
  have h : (q:ℝ)⁻¹ * ((q:ℝ)⁻¹ * (c:ℝ)⁻¹) ≤ (hidden q c a b).real {(0,0,j)} := by
    rw [hidden_mass]
    exact mul_le_mul (a.heavy (q := q)) (mul_le_mul_of_nonneg_right
      (b.heavy (q := q)) (by positivity)) (by positivity) measureReal_nonneg
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h 2)
  simp only [divisor,Nat.cast_pow,Nat.cast_mul]
  exact le_of_eq (by ring)

theorem density (i : ℤ) :
    (divisor q c:ℝ)⁻¹ ≤ (Line.independent (hidden q c a b)).real (selected q j i) := by
  let ν := hidden q c a b
  have pre : selected q j i = (({0,i} : Finset ℤ) : Set ℤ).pi
      (fun _ => ({(0,0,j)} : Set (Hint q c))) := by
    ext x
    simp [selected]
  refine (atom q j a b).trans ?_
  change (ν.real {(0,0,j)}) ^ 2 ≤ (Line.independent ν).real _
  rw [pre,measureReal_def (μ := Line.independent _),Line.independent,
    Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  by_cases e : 0 = i
  · subst i
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _),Finset.prod_singleton]
    exact pow_le_of_le_one measureReal_nonneg measureReal_le_one (by decide)
  rw [Finset.prod_pair e,ENNReal.toReal_mul,pow_two]
  exact le_rfl

end Sites
end CutOverlaps.History.Junction.Sharp
end

/-! Enumerate the freely resampled positions and integrate their count. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

namespace Sites
variable {q c : ℕ} [NeZero q] (j : Fin c) (n : ℕ) (x : Path (Hint q c))

def indices := Finset.univ.filter (fun i : Fin n => x ∈ selected q j i.val)
abbrev count := (indices j n x).card
def index (i : Fin (count j n x)) : Fin n := ((indices j n x).equivFin.symm i).val
def place (i : Fin (count j n x)) : ℤ := (index j n x i).val

theorem chosen (i : Fin (count j n x)) : x ∈ selected q j (place j n x i) :=
  (Finset.mem_filter.mp ((indices j n x).equivFin.symm i).property).2

theorem distinct : Function.Injective (place j n x) := by
  intro i k h
  apply (indices j n x).equivFin.symm.injective
  exact Subtype.ext (Fin.ext (Int.ofNat_inj.mp h))

theorem as_sum :
    (count j n x : ℝ) = ∑ i : Fin n, (selected q j i.val).indicator (fun _ => (1:ℝ)) x := by
  simp only [count,indices,Finset.natCast_card_filter,Set.indicator]

variable [NeZero c] (a b : Weight)

theorem count_integrable :
    Integrable (fun y => (count j n y:ℝ)) (Line.independent (hidden q c a b)) := by
  simp only [as_sum]
  exact integrable_finset_sum _ fun i _ => (integrable_const _).indicator (selected_m _ _ _)

theorem expected :
    n * (divisor q c:ℝ)⁻¹ ≤
      ∫ y, (count j n y:ℝ) ∂Line.independent (hidden q c a b) := by
  simp only [as_sum]
  rw [integral_finset_sum _ (fun i _ => (integrable_const _).indicator (selected_m _ _ _))]
  have l := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => density q j a b i.val)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at l
  refine l.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [integral_indicator (selected_m _ _ _),setIntegral_const,smul_eq_mul,mul_one]

end Sites
end CutOverlaps.History.Junction.Sharp
end

/-! A cyclic family of frames. In the concrete realization the good rows
are regular representations and the other rows have their means removed. -/

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction.Sharp
open CutOverlaps.History.Tail

variable {q c B : ℕ} [NeZero q] [NeZero c]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Frame (q c : ℕ) [NeZero q] (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  U : Fin q → E ≃ₗᵢ[ℝ] E
  v : Fin q → Fin c → E
  unit : U 0 = 1
  add : ∀ s t : Fin q, U (s+t) = U s * U t
  perm : ∀ (s t : Fin q) (j : Fin c), U s (v t j) = v (s+t) j
  spread : ∀ W : Submodule ℝ E, (∀ s j, v s j ∈ W) → W = ⊤
  distinct : ∀ (s t : Fin q) (j k : Fin c) (a b : ℝ),
    0 < a → 0 < b → a • v s j = b • v t k → s=t ∧ j=k ∧ a=b

namespace Frame
variable (F : Frame q c E)

omit [NeZero c] in
theorem sub (s t : Fin q) : F.U (s-t) = F.U s * (F.U t)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq,←F.add,sub_add_cancel]

theorem faithful : Function.Injective F.U := by
  intro s t h
  have e := congrArg (fun U : E ≃ₗᵢ[ℝ] E => U (F.v 0 0)) h
  simp only [F.perm,add_zero] at e
  exact (F.distinct s t 0 0 1 1 one_pos one_pos (by rw [e])).1

def ratio (B : ℕ) := (B:ℝ) / (B+1)

theorem ratio_pos (b : 0 < B) : 0 < ratio B := by unfold ratio; positivity

theorem ratio_small (B : ℕ) : ratio B < 1 := by
  rw [ratio,div_lt_one (by positivity)]
  linarith

def digit (z : Fin (B+1)) : ℝ := z.val+1

theorem digit_pos (z : Fin (B+1)) : 0 < digit z := by unfold digit; positivity

def input (b : 0 < B) : SimInput (Mark q c B) E where
  b x := digit x.2 • F.v x.1.2.1 x.1.2.2
  U x := F.U x.1.1
  r _ := ratio B
  pos _ := ratio_pos b
  small _ := ratio_small B

theorem injective (b : 0 < B) : Function.Injective (F.input b).f := by
  rintro ⟨⟨s,t,j⟩,x⟩ ⟨⟨u,v,k⟩,y⟩ h
  have off := congrArg (fun f : E ≃ᵃ[ℝ] E => f (0:E)) h
  simp only [SimInput.act,map_zero,smul_zero,add_zero] at off
  obtain ⟨rfl,rfl,he⟩ := F.distinct t v j k _ _ (digit_pos x) (digit_pos y) off
  have xy : x = y := by
    apply Fin.ext
    unfold digit at he
    exact_mod_cast add_right_cancel he
  subst y
  have lin : F.U s = F.U u := by
    ext z
    have hz := congrArg (fun f : E ≃ᵃ[ℝ] E => f z) h
    simp only [SimInput.act,input,add_right_inj] at hz
    exact smul_right_injective E (ratio_pos b).ne' hz
  rw [F.faithful lin]

end Frame
end CutOverlaps.History.Junction.Sharp
end
