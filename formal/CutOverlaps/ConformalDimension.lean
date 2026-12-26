import CutOverlaps.ConformalChart
import CutOverlaps.ConformalCuts
import CutOverlaps.PairCurveBalls
import CutOverlaps.PairMetricTransfer

/-! A finite view of the attractor by all short prefixes.
A single letter need not contract in the original Euclidean metric. -/
noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}

abbrev Short (A : Type*) (N : ℕ) := Σ n : Fin (N+1), Fin n.val → A

def plain (A : Type*) (N : ℕ) : Short A N := ⟨0,Fin.elim0⟩

def display (f : A → Lift E) (N : ℕ) (x : E) (w : Short A N) : E :=
  evaluate (product f (List.ofFn w.2)).act x

theorem display_plain (x : E) : display f N x (plain A N) = x := by
  change evaluate (product f (List.ofFn (Fin.elim0 : Fin 0 → A))).act x = x
  rw [List.ofFn_zero,product]
  rfl

theorem display_word (v : List A) (hv : v.length ≤ N) :
    ∃ w : Short A N, ∀ x, display f N x w = evaluate (product f v).act x := by
  refine ⟨⟨⟨v.length,by omega⟩,v.get⟩,fun x => ?_⟩
  change evaluate (product f (List.ofFn v.get)).act x = _
  rw [List.ofFn_get]

variable (q : Core Ω f)

def Late (N : ℕ) := ∀ n : ℕ, N ≤ n → q.c.constant * q.c.ratio ^ n ≤ 1

theorem late : ∃ N, q.Late N := by
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one q.c.ratio_pos.le q.c.ratio_lt).const_mul
    q.c.constant
  rw [mul_zero] at t
  exact eventually_atTop.1 (t.eventually (ge_mem_nhds zero_lt_one))

theorem word_bound (w : List A) {x y : E} (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist (evaluate (product f w).act x) (evaluate (product f w).act y) ≤
      (q.c.constant * q.c.ratio ^ w.length) * dist x y := by
  have u := product_forward f q.acts w
  have a := (product f w).scale_pos (some x)
  refine (sq_le_sq₀ dist_nonneg (mul_nonneg
    (mul_nonneg q.c.constant_pos.le (pow_nonneg q.c.ratio_pos.le _)) dist_nonneg)).mp ?_
  rw [(product f w).distance ((product f w).eval_eq u hx) ((product f w).eval_eq u hy),mul_pow,
    sq (q.c.constant * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (q.decay w hx) (q.decay w hy)
    ((product f w).scale_pos _).le (a.le.trans (q.decay w hx))) (sq_nonneg _)

variable [Fintype A]

theorem display_lower (x y : E) : dist x y ≤ dist (display f N x) (display f N y) := by
  simpa only [display_plain] using dist_le_pi_dist (display f N x) (display f N y) (plain A N)

theorem display_upper {x y : E} (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist (display f N x) (display f N y) ≤ q.c.constant * dist x y := by
  refine (dist_pi_le_iff (mul_nonneg q.c.constant_pos.le dist_nonneg)).mpr fun w =>
    (q.word_bound _ hx hy).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  exact mul_le_of_le_one_right q.c.constant_pos.le
    (pow_le_one₀ q.c.ratio_pos.le q.c.ratio_lt.le)

theorem display_contract (late : q.Late N) (i : A) {x y : E} (hx : x ∈ q.I) (hy : y ∈ q.I) :
    dist (display f N (evaluate (f i).act x)) (display f N (evaluate (f i).act y)) ≤
      dist (display f N x) (display f N y) := by
  refine (dist_pi_le_iff dist_nonneg).mpr fun w => ?_
  let v := List.ofFn w.2 ++ [i]
  have eq (z : E) (hz : z ∈ q.I) :
      display f N (evaluate (f i).act z) w = evaluate (product f v).act z := by
    rw [display,show v = _ from rfl,product_append,product,product,mul_one,
      Lift.eval_mul _ _ (q.acts i) hz]
  rw [eq x hx,eq y hy]
  by_cases hv : v.length ≤ N
  · obtain ⟨a,ha⟩ := display_word (f := f) v hv
    rw [←ha,←ha]
    exact dist_le_pi_dist _ _ _
  exact (q.word_bound v hx hy).trans ((mul_le_of_le_one_left dist_nonneg
    (late _ (by omega))).trans (display_lower _ _))

end Core
end CutOverlaps.Lorentz
end

/-! The extra coordinates give a compact model on which every letter is nonexpansive. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}

abbrev Model (f : A → Lift E) (N : ℕ) (K : Set E) := ↥(display f N '' K)

def read (z : Model f N K) : E := z.val (plain A N)

theorem read_mem (z : Model f N K) : read z ∈ K := by
  obtain ⟨v,hv,eq⟩ := z.property
  rwa [read,←eq,display_plain]

theorem restore (z : Model f N K) : display f N (read z) = z.val := by
  obtain ⟨v,_,eq⟩ := z.property
  rw [read,←eq,display_plain]

theorem read_inj : Function.Injective (read (f := f) (N := N) (K := K)) := by
  intro z y h
  exact Subtype.ext ((restore z).symm.trans ((congrArg (display f N) h).trans (restore y)))

variable [Fintype A] (q : Core Ω f)

theorem read_distance (x y : Model f N K) : dist (read x) (read y) ≤ dist x y :=
  dist_le_pi_dist x.val y.val (plain A N)

theorem continuous_read : Continuous (read (f := f) (N := N) (K := K)) :=
  (LipschitzWith.of_dist_le_mul (K := 1) (fun x y => by simpa using read_distance x y)).continuous

theorem continuous_display : ContinuousOn (display f N) q.I := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨q.c.constant,q.c.constant_pos.le⟩) ?_).continuousOn
  exact fun _ hx _ hy => q.display_upper hx hy

include q in
theorem compact_model (K_eq : K = range (point f o)) [FiniteDimensional ℝ E] (ho : o ∈ Ω)
    (N : ℕ) : CompactSpace (Model f N K) := by
  subst K
  exact isCompact_iff_compactSpace.mp ((q.compact_range ho).image_of_continuousOn
    (q.continuous_display.mono (q.range_inside ho)))

def lifted (h : ∀ i, (f i).forward K) (i : A) (z : Model f N K) : Model f N K :=
  ⟨display f N (evaluate (f i).act (read z)),_,(f i).eval_mem (h i) (read_mem z),rfl⟩

variable {q} (sub : K ⊆ q.I) (late : q.Late N) (h : ∀ i, (f i).forward K)

include sub late in
theorem nonexpanding (i : A) (x y : Model f N K) :
    dist (lifted h i x) (lifted h i y) ≤ dist x y := by
  have e := q.display_contract late i (sub (read_mem x)) (sub (read_mem y))
  rw [restore,restore] at e
  exact e

def letters (i : A) : Action (Model f N K) where
  map := ⟨lifted h i,(LipschitzWith.of_dist_le_mul (K := 1)
    (fun x y => by simpa using nonexpanding sub late h i x y)).continuous⟩
  contracts := nonexpanding sub late h i

theorem read_letter (i : A) (x : Model f N K) :
    (f i).act (some (read x)) = some (read ((letters sub late h i).map x)) := by
  rw [(f i).eval_eq (h i) (read_mem x)]
  exact congrArg some (display_plain (f := f) (N := N) _).symm

theorem injective_letters (i : A) : Function.Injective (letters sub late h i).map := by
  intro x y eq
  apply read_inj
  apply Option.some.inj
  apply (f i).act.injective
  rw [read_letter sub late h,read_letter sub late h,eq]

theorem read_many (x : Path A) (n : ℕ) (z : Model f N K) :
    (multiply f n x).act (some (read z)) =
      some (read ((multiply (letters sub late h) n x).map z)) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [show multiply f (n+1) x = multiply f n x * f (x n) from rfl,Lift.act_mul,
      read_letter sub late h,ih]
    rfl

end Core
end CutOverlaps.Lorentz
end

/-! Finitely many Euclidean readings recover the auxiliary distance up to a factor two. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}

abbrev UnitVector (E : Type*) [NormedAddCommGroup E] := {x : E // ‖x‖ = 1}

def resolves (T : Finset (UnitVector E)) :=
  ∀ x : E, ∀ r : ℝ, 0 ≤ r → (∀ a ∈ T, |⟪a.val,x⟫| ≤ r) → ‖x‖ ≤ 2*r

theorem directions (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ T : Finset (UnitVector E), resolves T := by
  let U (a : UnitVector E) := {x : E | 1/2 < |⟪a.val,x⟫|}
  have op (a : UnitVector E) : IsOpen (U a) := isOpen_lt continuous_const (by fun_prop)
  have cover : Metric.sphere (0 : E) 1 ⊆ ⋃ a, U a := by
    intro x hx
    have e : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    refine mem_iUnion.mpr ⟨⟨x,e⟩,?_⟩
    change (1:ℝ)/2 < |⟪x,x⟫|
    rw [real_inner_self_eq_norm_sq,e]
    norm_num
  obtain ⟨T,hit⟩ := (isCompact_sphere _ _).elim_finite_subcover U op cover
  refine ⟨T,?_⟩
  intro x t nn bound
  by_cases zero : x = 0
  · rw [zero,norm_zero]
    exact mul_nonneg zero_le_two nn
  have pos := norm_pos_iff.mpr zero
  have u : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr pos).le,
      inv_mul_cancel₀ pos.ne']
  obtain ⟨a,ha,large⟩ := mem_iUnion₂.mp (hit u)
  change (1:ℝ)/2 < |⟪a.val,‖x‖⁻¹ • x⟫| at large
  rw [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr pos),lt_inv_mul_iff₀ pos] at large
  linarith only [large,bound a ha]

def shown (eq : K = range (point f o)) (N : ℕ) (x : Path A) : Model f N K :=
  ⟨display f N (point f o x),Set.mem_image_of_mem _ (eq.symm ▸ mem_range_self x)⟩

theorem read_shown (eq : K = range (point f o)) (x : Path A) :
    read (shown eq N x) = point f o x := display_plain (f := f) (N := N) (point f o x)

variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] in
theorem displayed_mem (q : Core Ω f) (ho : o ∈ Ω) (x : Path A) (w : Short A N) :
    display f N (point f o x) w ∈ q.I :=
  Lift.eval_mem _ (product_forward f q.acts _) (q.member ho x)

theorem displayed_m (q : Core Ω f) (ho : o ∈ Ω) (N : ℕ) :
    Measurable (fun x => display f N (point f o x)) := by
  have lifted : Measurable (fun x => (⟨point f o x,q.member ho x⟩ : q.I)) :=
    (q.point_measurable ho).subtype_mk
  exact (continuousOn_iff_continuous_restrict.mp (q.continuous_display (N := N))).measurable.comp lifted

theorem shown_m (q : Core Ω f) (ho : o ∈ Ω) (eq : K = range (point f o)) (N : ℕ) :
    Measurable (shown eq N) := (q.displayed_m ho N).subtype_mk

end Core
end CutOverlaps.Lorentz
end

/-! A presentation of the original coding, with the original alphabet and no blocking. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))

def source (q : Core Ω f) (ho : o ∈ Ω) : Observation (Path A) E :=
  ⟨point f o,q.point_measurable ho⟩

theorem source_value (q : Core Ω f) (ho : o ∈ Ω) :
    (q.source ho).value = point f o := rfl

def readings (q : Core Ω f) (ho : o ∈ Ω) (N : ℕ) (T : Finset (UnitVector E)) :
    Coding A (Short A N × ↥T) where
  value x a := ⟪a.2.val.val, display f N (point f o x) a.1⟫
  measurable a := (show Continuous (fun z : E => ⟪a.2.val.val,z⟫) by fun_prop).measurable.comp
    ((measurable_pi_apply a.1).comp (q.displayed_m ho N))
  bound := ‖q.c.a‖ + q.c.M
  bounded x a := by
    apply (abs_real_inner_le_norm _ _).trans
    rw [a.2.val.property,one_mul,← dist_zero_left]
    exact (dist_triangle _ q.c.a _).trans
      (add_le_add (dist_zero_left _).le (q.c.near _ (q.displayed_mem ho x a.1)))
  future x y e := by rw [future x y e]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace E] [BorelSpace E] in
theorem located (q : Core Ω f) (ho : o ∈ Ω) (eq : K = range (point f o)) : K ⊆ q.I :=
  eq.symm ▸ q.range_inside ho

variable (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T)

def view (fine : resolves T) : Presentation (letters (q.located ho eq) late h)
    (Short A N × ↥T) where
  coding := q.readings ho N T
  point := shown eq N
  step x := by
    apply read_inj
    apply Option.some.inj
    rw [←read_letter, read_shown, read_shown,
      (f _).eval_eq (q.acts _) (q.member ho _),q.step_point ho x]
  upper x y a := by
    change |⟪a.2.val.val,display f N (point f o x) a.1⟫ -
      ⟪a.2.val.val,display f N (point f o y) a.1⟫| ≤
      dist (display f N (point f o x)) (display f N (point f o y))
    apply le_trans _ (dist_le_pi_dist _ _ a.1)
    rw [←inner_sub_right,dist_eq_norm]
    apply (abs_real_inner_le_norm _ _).trans
    rw [a.2.val.property,one_mul]
  lower x y r nn near := by
    change dist (display f N (point f o x)) (display f N (point f o y)) ≤ _
    refine (dist_pi_le_iff (by positivity)).mpr fun w => ?_
    rw [dist_eq_norm]
    apply fine _ _ nn
    intro a ha
    rw [inner_sub_right]
    exact near (w,⟨a,ha⟩)

theorem view_m : Measurable (view ho eq late h fine).point := q.shown_m ho eq N

end Core
end CutOverlaps.Lorentz
end

/-! The original one-step logarithmic speed is bounded, even if individual letters expand. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}

variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (q : Core Ω f) (ho : o ∈ Ω)

include q ho in
theorem speed_bounds : Measurable (speed f o) ∧ ∃ M : ℝ, ∀ w, ‖speed f o w‖ ≤ M := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  let h (i : A) (x : E) := bits ((f i).scale (some x))
  have cont (i : A) : ContinuousOn (h i) q.I := by
    have s : ContinuousOn (fun x => (f i).scale (some x)) q.I :=
      fun x hx => ((f i).scale_cont ((f i).regular (q.acts _) hx)).continuousWithinAt
    exact (s.log fun x _ => ((f i).scale_pos _).ne').neg.div_const _
  have m : Measurable (fun z : q.I × A => h z.2 z.1) :=
    measurable_from_prod_countable_left fun i =>
      (continuousOn_iff_continuous_restrict.mp (cont i)).measurable
  have tail : Measurable (fun w => (⟨point f o (shift 1 w),q.member ho _⟩ : q.I)) :=
    ((q.point_measurable ho).comp (measurable_shift 1)).subtype_mk
  have compact := isCompact_iUnion fun i => q.compact.image_of_continuousOn (cont i)
  obtain ⟨M,bd⟩ := isBounded_iff_forall_norm_le.mp compact.isBounded
  exact ⟨m.comp (tail.prodMk (measurable_pi_apply 0)), M,
    fun w => bd _ (mem_iUnion.mpr ⟨w 0,mem_image_of_mem _ (q.member ho (shift 1 w))⟩)⟩

def localScale (f : A → Lift E) (o : E) (n : ℕ) (x : Path A) :=
  (multiply f n x).scale (some (point f o (shift n x)))

include q ho in
theorem clock_limit (p : Process A) :
    ∀ᵐ x ∂p.law, Tendsto (fun n : ℕ => bits (localScale f o n x) / n) atTop
      (𝓝 (exponent f o p)) := by
  obtain ⟨ms,M,bound⟩ := q.speed_bounds ho
  have high (x) := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (bound x))
  have it := q.speed_integrable ho p
  have erg := p.ergodic (b := 1) one_ne_zero
  apply Information.almost_limit
  · intro t lt
    simpa only [localScale,q.exact_sum ho,Drift.path_total] using
      Drift.point_lower erg ms it high lt
  intro t gt
  have h : -t < ∫ x, -speed f o x ∂p.law := by
    rw [integral_neg]
    exact neg_lt_neg gt
  have low (x) : -speed f o x ≤ M :=
    (neg_le_abs _).trans ((Real.norm_eq_abs _).ge.trans (bound x))
  filter_upwards [Drift.point_lower erg ms.neg it.neg low h] with x hx
  filter_upwards [hx] with n hn
  simp only [Drift.path_total,Finset.sum_neg_distrib] at hn
  rw [localScale,q.exact_sum ho]
  linarith

end Core
end CutOverlaps.Lorentz
end

/-! An injective measurable change of observation preserves all conditional costs. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}

section
variable {S X Y : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]
    {U : Observation S X} {V : Observation S Y} {μ : Measure S} [IsFiniteMeasure μ]

theorem reading_le {b : X → Y} (m : Measurable b) (e : ∀ x, b (U.value x) = V.value x)
    (P Q : Cells S) : U.cost μ P Q ≤ V.cost μ P Q := by
  apply V.le_cost
  intro R
  have eq : U.read (R.read m) = V.read R := by
    apply Cells.ext
    intro x
    ext y
    change b (U.value y) ∈ R.atPoint (b (U.value x)) ↔ V.value y ∈ R.atPoint (V.value x)
    rw [e,e]
  rw [←eq]
  apply U.cost_le

theorem reading_eq [Nonempty S] {b : X → Y} (m : MeasurableEmbedding b)
    (e : ∀ x, b (U.value x) = V.value x)
    (P Q : Cells S) : U.cost μ P Q = V.cost μ P Q := by
  apply le_antisymm (reading_le m.measurable e P Q)
  let u := U.value (Classical.arbitrary S)
  apply reading_le (m.measurable_extend measurable_id (measurable_const (a := u)))
  intro x
  rw [← e,m.injective.extend_apply,id_eq]

end

variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))

variable [Nonempty A] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T)
    (p : Process A)

theorem same_cost (P Q : Cells (Path A)) :
    ((view ho eq late h fine).observed (view_m ho eq late h fine)).cost p.law P Q =
      (q.source ho).cost p.law P Q := by
  letI := q.compact_model eq ho N
  have m : MeasurableEmbedding (read (f := f) (N := N) (K := K)) :=
    (continuous_read.isClosedEmbedding read_inj).measurableEmbedding
  exact reading_eq m (fun x => read_shown eq x) P Q

theorem same_alone (P : Cells (Path A)) :
    ((view ho eq late h fine).observed (view_m ho eq late h fine)).alone p P =
      (q.source ho).alone p P := same_cost ho eq late h fine p P _

end Core
end CutOverlaps.Lorentz
end

/-! Use the exact two-point distance formula, taking the derivative at the realized tail. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}

variable [FiniteDimensional ℝ E] (q : Core Ω f) (ho : o ∈ Ω)
include q ho in
theorem two_point (n : ℕ) (x y : Path A) (agree : block 0 n y = block 0 n x) :
    let v := dist (point f o x) (point f o y)
    let u := dist (point f o (shift n x)) (point f o (shift n y))
    localScale f o n x * u ≤ q.c.distortion * v ∧
      v ≤ q.c.distortion * localScale f o n x * u := by
  have act (z : Path A) : (multiply f n z).act (some (point f o (shift n z))) =
      some (point f o z) := by
    rw [Lift.eval_eq _ (q.path_forward n z) (q.inside (q.member ho _)),q.prefix_point ho]
  have ay := act y
  rw [multiply_depends f n agree] at ay
  have eq := (multiply f n x).distance (act x) ay
  let a := (multiply f n x).scale (some (point f o (shift n x)))
  let b := (multiply f n x).scale (some (point f o (shift n y)))
  have pa : 0 < a := Lift.scale_pos _ _
  have pb : 0 < b := Lift.scale_pos _ _
  have cp (z w : Path A) :
      (multiply f n x).scale (some (point f o (shift n z))) ≤
        q.c.distortion^2 * (multiply f n x).scale (some (point f o (shift n w))) := by
    have c := q.compare (List.ofFn (block 0 n x))
      (q.member ho (shift n z)) (q.member ho (shift n w))
    rw [product_path] at c
    refine c.trans (mul_le_mul_of_nonneg_right ?_ (Lift.scale_pos _ _).le)
    nlinarith [q.c.distortion_ge]
  have lo : a ≤ q.c.distortion^2 * b := cp x y
  have hi : b ≤ q.c.distortion^2 * a := cp y x
  have pd := q.c.distortion_pos
  dsimp only [localScale]
  constructor
  · apply (sq_le_sq₀ (mul_nonneg pa.le dist_nonneg) (mul_nonneg pd.le dist_nonneg)).mp
    rw [mul_pow,mul_pow,eq,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change a^2 ≤ q.c.distortion^2 * (a*b)
    nlinarith only [mul_le_mul_of_nonneg_left lo pa.le]
  · apply (sq_le_sq₀ dist_nonneg
      (mul_nonneg (mul_nonneg pd.le pa.le) dist_nonneg)).mp
    rw [eq,mul_pow,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change a*b ≤ q.c.distortion^2 * a^2
    nlinarith only [mul_le_mul_of_nonneg_left hi pa.le]

def factor (q : Core Ω f) := q.c.constant * q.c.distortion

omit [FiniteDimensional ℝ E] in
theorem factor_pos : 0 < q.factor := mul_pos q.c.constant_pos q.c.distortion_pos

variable [Fintype A] (eq : K = range (point f o)) (N : ℕ)

include q ho in
theorem model_bounds (n : ℕ) (x y : Path A) (agree : block 0 n y = block 0 n x) :
    let v := dist (shown eq N x) (shown eq N y)
    let u := dist (shown eq N (shift n x)) (shown eq N (shift n y))
    localScale f o n x * u ≤ q.factor * v ∧ v ≤ q.factor * localScale f o n x * u := by
  have high (z w : Path A) : dist (shown eq N z) (shown eq N w) ≤
      q.c.constant * dist (point f o z) (point f o w) :=
    q.display_upper (q.member ho z) (q.member ho w)
  have low (z w : Path A) : dist (point f o z) (point f o w) ≤ dist (shown eq N z) (shown eq N w) :=
    display_lower (f := f) (N := N) _ _
  obtain ⟨l,r⟩ := q.two_point ho n x y agree
  have pc := q.c.constant_pos
  have pd := q.c.distortion_pos
  have ps : 0 < localScale f o n x := Lift.scale_pos _ _
  dsimp only [factor]
  constructor
  · refine (mul_le_mul_of_nonneg_left (high _ _) ps.le).trans ?_
    rw [mul_left_comm, mul_assoc q.c.constant]
    exact mul_le_mul_of_nonneg_left
      (l.trans (mul_le_mul_of_nonneg_left (low _ _) pd.le)) pc.le
  · refine (high _ _).trans ?_
    rw [mul_assoc _ _ (dist _ _),mul_assoc q.c.constant,← mul_assoc q.c.distortion]
    exact mul_le_mul_of_nonneg_left
      (r.trans (mul_le_mul_of_nonneg_left (low _ _) (mul_pos pd ps).le)) pc.le

end Core
end CutOverlaps.Lorentz
end

/-! Projective information on the original points and exact dimensionality in the actual Euclidean metric. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))
variable [Nonempty A] [Nontrivial E] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T) (p : Process A)

def scale_data : ScaleData (view ho eq late h fine) p where
  meas := view_m ho eq late h fine
  inj := injective_letters (q.located ho eq) late h
  χ := exponent f o p
  positive := q.positive ho p
  scale := localScale f o
  pos _ _ := Lift.scale_pos _ _
  rate := q.clock_limit ho p
  M := q.factor
  big := q.factor_pos
  lower n x y a := (q.model_bounds ho eq N n x y a).1
  upper n x y a := (q.model_bounds ho eq N n x y a).2

omit [Nontrivial E] in
theorem same_moved (n : ℕ) (P : Cells (Path A)) :
    (((view ho eq late h fine).observed (view_m ho eq late h fine)).moved n).alone p P =
      ((q.source ho).moved n).alone p P := by
  letI := q.compact_model eq ho N
  have m : MeasurableEmbedding (read (f := f) (N := N) (K := K)) :=
    (continuous_read.isClosedEmbedding read_inj).measurableEmbedding
  exact reading_eq m (fun x => read_shown eq (shift n x)) P _

omit [Nontrivial E] in
theorem same_projection :
    ((view ho eq late h fine).observed (view_m ho eq late h fine)).projection p =
    (q.source ho).projection p := by
  rw [Observation.projection,Observation.projection,same_moved,same_alone]

def localDimension (q : Core Ω f) (ho : o ∈ Ω) (p : Process A) :=
  (q.source ho).projection p / exponent f o p

theorem local_formula :
    Ball.Hausdorff (p.law.map (point f o)) (q.localDimension ho p) ∧
    0 ≤ q.localDimension ho p := by
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := directions E
  let R := range (point f o)
  letI := q.compact_model (K := R) rfl ho N
  let d := scale_data ho (K := R) rfl late (q.range_forward ho) fine p
  have ie : d.dimension = q.localDimension ho p := by
    exact congrArg (· / exponent f o p)
      (same_projection ho (K := R) rfl late (q.range_forward ho) fine p)
  rw [←ie]
  refine ⟨?_,d.nonnegative⟩
  have m := q.shown_m ho (K := R) rfl N
  have hd := d.hausdorff m (fun _ _ => rfl)
  refine Curve.transport m (q.point_measurable ho) (show (0:ℝ) < max 1 q.c.constant from lt_max_of_lt_left one_pos) ?_ ?_ d.nonnegative hd.pointwise
  · intro x y
    exact (display_lower (f := f) (N := N) _ _).trans
      (le_mul_of_one_le_left dist_nonneg (le_max_left _ _))
  intro x y
  exact (q.display_upper (N := N) (q.member ho y) (q.member ho x)).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

end Core
end CutOverlaps.Lorentz
end

/-! The nonexpanding model remembers exactly the restrictions of products to the minimal sphere. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))
variable [Nonempty A] [Nontrivial E] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T) (p : Process A)

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem same_products (rich : Rich K) (n : ℕ) :
    productLabel (letters (q.located ho eq) late h) n = productLabel (intrinsic f h) n := by
  apply Cells.ext
  intro x
  ext y
  rw [product_eq,product_eq,intrinsic_eq f h,restricted_iff f rich]
  unfold full
  rw [product_path,product_path]
  constructor
  · intro e z hz
    let v : Model f N K := ⟨display f N z,z,hz,rfl⟩
    have r : read v = z := display_plain (f := f) (N := N) z
    rw [←r,read_many (q.located ho eq) late h,read_many (q.located ho eq) late h,e]
  intro e
  apply Action.map_injective
  apply ContinuousMap.ext
  intro z
  apply read_inj
  apply Option.some.inj
  rw [←read_many,←read_many]
  exact e _ (read_mem z)

omit [Nontrivial E]

theorem information (n : ℕ) :
    (q.source ho).pointInfo p n = n*(q.source ho).projection p + (q.source ho).tailInfo p n := by
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := directions E
  let K := range (point f o)
  letI := q.compact_model (K := K) rfl ho N
  have e := (view ho (K := K) rfl late (q.range_forward ho) fine).info_eq
    (view_m ho rfl late (q.range_forward ho) fine)
    (injective_letters (q.located ho rfl) late (q.range_forward ho)) p n
  rw [Observation.pointInfo,Observation.tailInfo,same_projection,same_alone,same_moved] at e
  exact e

theorem information_limit :
    Tendsto (fun n => (q.source ho).pointInfo p n / n) atTop
      (𝓝 ((q.source ho).projection p)) := by
  have t := (tendsto_const_nhds (x := (q.source ho).projection p)).add
    ((q.source ho).tail_limit p (fun _ _ e => future _ _ e))
  rw [add_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have nz : (n:ℝ) ≠ 0 := by positivity
  rw [q.information ho p n,add_div,mul_div_cancel_left₀ _ nz]

include eq in
theorem product_information (rich : Rich K) (n : ℕ) :
    ((q.source ho).moved n).alone p (productLabel (intrinsic f h) n) -
      (q.source ho).alone p (productLabel (intrinsic f h) n) =
        n*(q.source ho).projection p := by
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := directions E
  letI := q.compact_model eq ho N
  let s := view ho eq late h fine
  have ms := view_m ho eq late h fine
  have inj := injective_letters (q.located ho eq) late h
  let F := letters (q.located ho eq) late h
  have seen : (words A n).refines (productLabel F n) :=
    fun x y e => (product_eq F n x y).mpr (multiply_depends F n e)
  have e := s.telescope ms inj p n
  rw [Observation.increment,Observation.decompose _ p seen,Observation.decompose _ p seen,
    s.cost_product ms inj p,add_sub_add_right_eq_sub] at e
  unfold s F at e
  rw [same_projection,same_moved,same_alone,same_products ho eq late h rich] at e
  exact e

end Core
end CutOverlaps.Lorentz
end

/-! The conditional entropy of an exact product has slope equal to the entire entropy defect. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))
variable [Nonempty A] [Nontrivial E] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T) (p : Process A)

omit [Nontrivial E]

open Cells

omit [Fintype A] [MeasurableSingletonClass A] [Nonempty A] in
theorem info_refines {X : Type*} [MeasurableSpace X] (Y : Observation (Path A) X)
    {P Q : Cells (Path A)} (e : P.refines Q) :
    entropyOf p Q - Y.alone p Q ≤ entropyOf p P - Y.alone p P := by
  have t := swap_cost p P Q
  have z : Cells.entropy p.law univ Q P = 0 := by
    simp only [Cells.entropy,score,absorbed e,sub_self,integral_zero]
  rw [z,add_zero] at t
  have u := Y.cost_le p.law P Q (blank X)
  have b : (Y.read (blank X)) = trivialCells A := by
    apply Cells.ext
    intro x
    ext y
    simp [Observation.read,Cells.read,blank,trivialCells,Cells.byLabel]
  rw [b,Cells.pair_comm,pair_trivial] at u
  rw [Y.decompose p e]
  linarith only [t,u]

include eq in
theorem defect_limit (rich : Rich K) :
    Tendsto (fun n => (q.source ho).alone p (productLabel (intrinsic f h) n) / n)
      atTop (𝓝 (rateOf (intrinsic f h) p - (q.source ho).projection p)) := by
  let P := productLabel (intrinsic f h)
  let Y := q.source ho
  have tail : Tendsto (fun n => ((Y.moved n).alone p (P n)) / n) atTop
      (𝓝 (rateOf (intrinsic f h) p)) := by
    have low := (rate_limit (intrinsic f h) p).sub (Y.tail_limit p (fun _ _ e => future _ _ e))
    rw [sub_zero] at low
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le low (rate_limit (intrinsic f h) p) ?_
      (fun n => div_le_div_of_nonneg_right ((Y.moved n).alone_le p (P n)) (Nat.cast_nonneg _))
    intro n
    dsimp
    rw [←sub_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have seen : (words A n).refines (P n) :=
      fun x y e => (product_eq _ n x y).mpr (multiply_depends _ n e)
    exact sub_le_comm.mp (info_refines p (Y.moved n) seen)
  refine (tail.sub (tendsto_const_nhds (x := Y.projection p))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have e := q.product_information ho eq h p rich n
  have nz : (n:ℝ) ≠ 0 := by positivity
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm,←sub_eq_iff_eq_add,←sub_div]
  exact (congrArg (· / (n:ℝ)) e).trans (mul_div_cancel_left₀ _ nz)

include eq in
theorem projection_bound (rich : Rich K) :
    (q.source ho).projection p ≤ rateOf (intrinsic f h) p := by
  apply sub_nonneg.mp
  exact ge_of_tendsto' (q.defect_limit ho eq h p rich)
    fun n => div_nonneg ((q.source ho).alone_nonneg p _) (Nat.cast_nonneg _)

end Core
end CutOverlaps.Lorentz
end

/-! Dichotomy in the full span. A failure of the dimension formula forces linear conditional cost at every large length. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))
variable [Nonempty A] [Nontrivial E] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T) (p : Process A)

open Module

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] in
theorem full_products (span : hull K = ⊤) (n : ℕ) :
    productLabel (intrinsic f h) n = productLabel (ambient f) n := by
  apply Cells.ext
  intro x
  ext y
  rw [product_eq,product_eq,intrinsic_eq f h,ambient_eq]
  constructor
  · intro e
    funext z
    exact congrFun e ⟨z,show ray z ∈ hull K by rw [span]; trivial⟩
  intro e
  funext z
  exact congrFun e z.val

omit [Nontrivial E] in
include eq h in
theorem ambient_defect (span : hull K = ⊤)
    (moves : ¬∃ x : Option E, ∀ i, (f i).act x = x) :
    Tendsto (fun n => (q.source ho).alone p (productLabel (ambient f) n) / n)
      atTop (𝓝 (rateOf (ambient f) p - (q.source ho).projection p)) := by
  have e : productLabel (intrinsic f h) = productLabel (ambient f) :=
    funext (full_products h span)
  have r : rateOf (intrinsic f h) p = rateOf (ambient f) p := by
    have u := rate_limit (intrinsic f h) p
    rw [e] at u
    exact tendsto_nhds_unique u (rate_limit (ambient f) p)
  have d := q.defect_limit ho eq h p (q.rich ho eq moves)
  rwa [e,r] at d

theorem ambient_bound : q.localDimension ho p ≤ finrank ℝ E := by
  obtain ⟨m,nn⟩ := q.local_formula ho p
  haveI := Measure.isProbabilityMeasure_map (q.point_measurable ho).aemeasurable
    (μ := p.law)
  have le := m.positive univ (by simp)
  rw [Real.dimH_univ_eq_finrank] at le
  simpa only [ENNReal.toReal_ofReal nn,ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (by simp) le

theorem by_defect (span : hull (range (point f o)) = ⊤)
    (moves : ¬∃ x : Option E, ∀ i, (f i).act x = x)
    (exclude : q.localDimension ho p < finrank ℝ E → ∀ δ : ℝ, 0 < δ →
      (∀ᶠ n : ℕ in atTop, n * δ ≤ (q.source ho).alone p (productLabel (ambient f) n)) → False) :
    Ball.Hausdorff (p.law.map (point f o))
      (min (finrank ℝ E : ℝ) (rateOf (ambient f) p / exponent f o p)) := by
  have t := q.ambient_defect ho rfl (q.range_forward ho) p span moves
  have le : (q.source ho).projection p ≤ rateOf (ambient f) p :=
    sub_nonneg.mp (ge_of_tendsto' t fun n =>
      div_nonneg ((q.source ho).alone_nonneg p _) (Nat.cast_nonneg _))
  have u : q.localDimension ho p ≤ rateOf (ambient f) p / exponent f o p :=
    div_le_div_of_nonneg_right le (q.positive ho p).le
  suffices e : q.localDimension ho p =
      min (finrank ℝ E : ℝ) (rateOf (ambient f) p / exponent f o p) by
    rw [←e]
    exact (q.local_formula ho p).1
  rcases (q.ambient_bound ho p).eq_or_lt with e|d
  · exact e.trans (min_eq_left (e ▸ u)).symm
  rcases le.eq_or_lt with e|s
  · unfold localDimension at *
    rw [← e,min_eq_right d.le]
  obtain ⟨δ,δpos,below⟩ := exists_between (sub_pos.mpr s)
  exfalso
  apply exclude d δ δpos
  filter_upwards [t.eventually (lt_mem_nhds below),eventually_gt_atTop 0] with n cost pos
  rw [mul_comm]
  exact ((lt_div_iff₀ (by positivity : (0 : ℝ) < n)).mp cost).le

end Core
end CutOverlaps.Lorentz
end

/-! One fixed sequence of grids for all increments, reports and terminal tests. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] {q : Core Ω f}
    (ho : o ∈ Ω) (eq : K = range (point f o))
variable [Nonempty A] [Nontrivial E] (late : q.Late N) (h : ∀ i, (f i).forward K)
    {T : Finset (UnitVector E)} (fine : resolves T) (p : Process A)

open Angles

omit [MeasurableSpace E] [BorelSpace E] [Nonempty A] [Nontrivial E] in
include q ho in
theorem localScale_m (n : ℕ) :
    Measurable fun x => bits (localScale f o n x) := by
  simp only [localScale,q.exact_sum ho]
  exact Finset.measurable_fun_sum _ fun j _ => (q.speed_bounds ho).1.comp (measurable_shift _)

include fine late in
theorem grid_estimates :
    UniformProfile p (q.readings ho N T) (q.localDimension ho p) ∧
    Tendsto (fun L : ℕ => entropyOf p ((q.readings ho N T).cell 0 L) / L) atTop
      (𝓝 (q.localDimension ho p)) := by
  let K := range (point f o)
  letI := q.compact_model (K := K) rfl ho N
  let d := scale_data ho (K := K) rfl late (q.range_forward ho) fine p
  have ie : d.dimension = q.localDimension ho p := by
    exact congrArg (· / exponent f o p)
      (same_projection ho (K := K) rfl late (q.range_forward ho) fine p)
  rw [←ie]
  exact ⟨d.profile (q.localScale_m ho),d.metric_mean (q.localScale_m ho)⟩

omit [Nontrivial E] [Nonempty A] in
include fine in
theorem near_grid (N L : ℕ) {x y : Path A}
    (cell : y ∈ ((q.readings ho N T).cell 0 L).atPoint x) :
    dist (point f o x) (point f o y) ≤ 2*period L := by
  rw [dist_eq_norm]
  refine fine _ _ (period_pos _).le fun v hv => ?_
  have le := Coding.within_of_cell cell (plain A N,⟨v,hv⟩)
  simpa only [readings,display_plain,inner_sub_right] using le

omit [Nontrivial E] [Nonempty A] in
theorem grid_coordinate (N : ℕ) (T : Finset (UnitVector E)) (x y : Path A)
    (i : Short A N × ↥T) :
    |(q.readings ho N T).value x i - (q.readings ho N T).value y i| ≤
      q.c.constant * dist (point f o x) (point f o y) := by
  change |⟪i.2.val.val, display f N (point f o x) i.1⟫ -
      ⟪i.2.val.val, display f N (point f o y) i.1⟫| ≤ _
  rw [← inner_sub_right]
  apply (abs_real_inner_le_norm _ _).trans
  rw [i.2.val.property,one_mul,←dist_eq_norm]
  exact (dist_le_pi_dist (display f N _) (display f N _) i.1).trans
    (q.display_upper (q.member ho x) (q.member ho y))

end Core
end CutOverlaps.Lorentz
end
