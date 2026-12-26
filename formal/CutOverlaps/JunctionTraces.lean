import CutOverlaps.JunctionStates
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

/-! A common equivalence class. No measurability of the quotient is needed. -/
namespace Bridge
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem one_class {p : Measure (X × Y)} [IsProbabilityMeasure p]
    (ac : p ≪ p.fst.prod p.snd) (tr : CommonStates.Readout.Trivial p)
    {R : X → Y → Prop} (m : MeasurableSet {z : X × Y | R z.1 z.2})
    (full : ∀ᵐ z ∂p, R z.1 z.2)
    {S : X → X → Prop} (ms : ∀ a, MeasurableSet {x | S a x})
    (agree : ∀ x y, R x y → ∀ a, S a x ↔ R a y) :
    ∃ a, ∀ᵐ y ∂p.snd, R a y := by
  have pos : ∃ a, ¬ ∀ᵐ y ∂p.snd, ¬ R a y := by
    by_contra! h
    have neg : ∀ᵐ z ∂p.fst.prod p.snd, ¬ R z.1 z.2 := by
      apply (Measure.ae_prod_iff_ae_ae m.compl).mpr
      exact Eventually.of_forall fun a => by simpa using h a
    obtain ⟨z, h₁, h₂⟩ := (full.and (ac.ae_le neg)).exists
    exact h₂ h₁
  obtain ⟨a, ha⟩ := pos
  let B := {y | R a y}
  have mb : MeasurableSet B := (measurable_const.prodMk measurable_id) m
  have common : CommonStates.Readout.CommonEvent p (Prod.snd ⁻¹' B) := by
    refine ⟨{x | S a x}, B, ms a, mb, ?_, EventuallyEq.rfl⟩
    filter_upwards [full] with z hz
    exact propext (agree z.1 z.2 hz a).symm
  refine ⟨a, (ae_map_iff measurable_snd.aemeasurable mb).mpr ?_⟩
  rcases tr _ common with h|h
  · exfalso
    apply ha
    apply (ae_map_iff measurable_snd.aemeasurable mb.compl).mpr
    filter_upwards [h] with z hz
    exact fun hz' => Set.notMem_empty z (Eq.mp hz hz')
  · filter_upwards [h] with z hz
    exact Eq.mpr hz (Set.mem_univ z)

end Bridge
end CutOverlaps.History.Junction
end

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

/-! Asymptotic agreement across a dominated cut forces agreement
with a deterministic sequence. The target need not be compact. -/
namespace Bridge
variable {D X Y : Type*} [PseudoMetricSpace D] [MeasurableSpace X] [MeasurableSpace Y]

def Close (u v : ℕ → D) := Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)

theorem Close.symm {u v : ℕ → D} (h : Close u v) : Close v u := by
  simpa only [Close, dist_comm] using h

theorem Close.trans {u v w : ℕ → D} (h : Close u v) (k : Close v w) : Close u w := by
  unfold Close at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => dist (u n) (v n) + dist (v n) (w n)) atTop (𝓝 0) from
      by simpa using h.add k)
  · exact fun _ => dist_nonneg
  · exact fun _ => dist_triangle _ _ _

theorem rigid {p : Measure (X × Y)} [IsProbabilityMeasure p]
    (ac : p ≪ p.fst.prod p.snd) (tr : CommonStates.Readout.Trivial p)
    {u : X → ℕ → D} {v : Y → ℕ → D}
    (m : ∀ n, Measurable fun z : X × Y => dist (u z.1 n) (v z.2 n))
    (mu : ∀ a n, Measurable fun x => dist (u a n) (u x n))
    (full : ∀ᵐ z ∂p, Close (u z.1) (v z.2)) :
    ∃ a, ∀ᵐ y ∂p.snd, Close (u a) (v y) :=
  one_class ac tr (R := fun x y => Close (u x) (v y))
    (measurableSet_tendsto _ m) full (S := fun a x => Close (u a) (u x))
    (fun a => measurableSet_tendsto _ (mu a))
    (fun _ _ h _ => ⟨fun s => s.trans h,fun s => s.trans h.symm⟩)

end Bridge
end CutOverlaps.History.Junction
end

/-! Pass a bounded vanishing test from one law to any law absolutely continuous with respect to it. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge

theorem lift_weak {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ac : μ ≪ ν)
    {F : ℕ → X → ℝ} (mf : ∀ n, Measurable (F n)) (bound : ∀ n x, |F n x| ≤ 1)
    (weak : ∀ w : X → ℝ, Measurable w → (∀ x, w x ∈ Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ x, w x * F n x ∂ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  obtain ⟨k,hk,small⟩ := ((eventually_ge_atTop 1).and
    ((tail_tends_to_zero ac).eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
      (half_pos pos))))).exists
  let B := excess ν μ k
  have mb : MeasurableSet B := excess_measurable _ _ _
  have hB : μ.real B < ε/2 := ENNReal.toReal_lt_of_lt_ofReal small
  have kp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  let w := Bᶜ.indicator fun x => (μ.rnDeriv ν x).toReal / k
  have mw : Measurable w := ((μ.measurable_rnDeriv ν).ennreal_toReal.div_const _).indicator mb.compl
  have hw (x) : w x ∈ Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ B
    · simp [w,hx]
    rw [show w x = _ from indicator_of_mem (mem_compl hx) _]
    refine ⟨div_nonneg ENNReal.toReal_nonneg kp.le,(div_le_one kp).mpr ?_⟩
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top k)
      (show μ.rnDeriv ν x ≤ k from le_of_not_gt hx)
  have z : Tendsto (fun n => (k:ℝ) * ∫ x, w x * F n x ∂ν) atTop (𝓝 0) := by
    simpa using (weak w mw hw).const_mul (k:ℝ)
  filter_upwards [z.eventually (Metric.ball_mem_nhds 0 (half_pos pos))] with n hn
  have eq : (k:ℝ) * (∫ x, w x * F n x ∂ν) = ∫ x, Bᶜ.indicator (F n) x ∂μ := by
    rw [← integral_toReal_rnDeriv_mul ac,←integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ B
    · simp [w,hx]
    simp only [w,indicator_of_mem (mem_compl hx)]
    field_simp
  have it : Integrable (F n) μ := (integrable_const (1:ℝ)).mono' (mf n).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact bound n x)
  have err : ‖∫ x in B, F n x ∂μ‖ ≤ μ.real B := by
    simpa using norm_integral_le_of_norm_le (integrable_const (1:ℝ) (μ := μ.restrict B))
      (f := F n) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact bound n x)
  rw [dist_zero_right,eq,integral_indicator mb.compl] at hn
  rw [dist_zero_right,←integral_add_compl mb it]
  exact lt_of_le_of_lt (norm_add_le _ _) (by linarith)

end Bridge
end CutOverlaps.History.Junction
end

/-! A two-sided formulation using only the original coordinates. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge

variable {A D : Type*} [MeasurableSpace A] [PseudoMetricSpace D] [MeasurableSpace D]
  [BorelSpace D] [SecondCountableTopology D]

def leftPad (x : Stream A) : Path A := fun i => x (-i-1).toNat
def rightPad (x : Stream A) : Path A := fun i => x i.toNat

theorem leftPad_m : Measurable (leftPad (A := A)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _
theorem rightPad_m : Measurable (rightPad (A := A)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

omit [MeasurableSpace A] in
theorem leftPad_past (x : Path A) (i : ℤ) (hi : i < 0) : leftPad (past x) i = x i := by
  change x (-(((-i-1).toNat:ℕ):ℤ)-1) = _
  congr 1
  omega

omit [MeasurableSpace A] in
theorem rightPad_future (x : Path A) (i : ℤ) (hi : 0 ≤ i) : rightPad (future x) i = x i := by
  rw [rightPad, future_at, Int.toNat_of_nonneg hi]

theorem deterministic (p : Law A) (tr : CommonStates.Readout.Trivial p.pair)
    {u v : ℕ → Path A → D} (mu : ∀ n, Measurable (u n)) (mv : ∀ n, Measurable (v n))
    (pastOnly : ∀ n x y, (∀ i : ℤ, i < 0 → x i = y i) → u n x = u n y)
    (futureOnly : ∀ n x y, (∀ i : ℤ, 0 ≤ i → x i = y i) → v n x = v n y)
    (same : ∀ᵐ x ∂p.μ, Close (fun n => u n x) (fun n => v n x)) :
    ∃ c : ℕ → D, ∀ᵐ x ∂p.μ, Close c (fun n => v n x) := by
  let l := fun a : Stream A => fun n => u n (leftPad a)
  let r := fun b : Stream A => fun n => v n (rightPad b)
  have ml (n : ℕ) : Measurable fun a => l a n := (mu n).comp leftPad_m
  have mr (n : ℕ) : Measurable fun b => r b n := (mv n).comp rightPad_m
  have mm (n : ℕ) : Measurable fun z : Stream A × Stream A => dist (l z.1 n) (r z.2 n) :=
    ((ml n).comp measurable_fst).dist ((mr n).comp measurable_snd)
  have leq (x : Path A) : l (past x) = fun n => u n x :=
    funext fun n => pastOnly _ _ _ (leftPad_past x)
  have req (x : Path A) : r (future x) = fun n => v n x :=
    funext fun n => futureOnly _ _ _ (rightPad_future x)
  have full : ∀ᵐ z ∂p.pair, Close (l z.1) (r z.2) := by
    apply (ae_map_iff (CommonStates.Process.m_cut 0).aemeasurable
      (measurableSet_tendsto _ mm)).mpr
    filter_upwards [same] with x hx
    change Close (l (past x)) (r (future x))
    rwa [leq,req]
  obtain ⟨a,ha⟩ := rigid p.domination tr mm (fun _ n => measurable_const.dist (ml n)) full
  refine ⟨l a,?_⟩
  have h := ae_of_ae_map (CommonStates.Process.m_cut 0).aemeasurable
    (ae_of_ae_map measurable_snd.aemeasurable ha)
  filter_upwards [h] with x hx
  change Close (l a) (r (future x)) at hx
  rwa [req] at hx

end Bridge
end CutOverlaps.History.Junction
end

/-! Finite future tests. Their horizons have no common upper bound. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Reads (n : ℕ) {D : Type*} (h : Path A → D) :=
  ∀ x y, (∀ i : ℤ, 0 ≤ i → i < n → x i = y i) → h x = h y

theorem Reads.meas {D : Type*} [MeasurableSpace D] [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n : ℕ} {h : Path A → D} (r : Reads n h) :
    Measurable h := by
  let f := fun (x : Path A) (j : Fin n) => x j
  have mf : Measurable f := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have eq : ∀ x y, f x = f y → h x = h y := by
    intro x y same
    apply r x y
    intro i p q
    have e := congrFun same ⟨i.toNat,by omega⟩
    simpa only [f,Int.toNat_of_nonneg p] using e
  intro s _
  rw [show h ⁻¹' s = f ⁻¹' (f '' (h ⁻¹' s)) by
    ext x
    constructor
    · exact fun hx => ⟨x,hx,rfl⟩
    · rintro ⟨y,hy,same⟩
      change h x ∈ s
      rwa [←eq y x same]]
  exact mf (Set.to_countable _).measurableSet

structure Test (A E : Type*) [NormedAddCommGroup E] where
  get : Path A → E
  width : ℕ
  reads : Reads width get
  bound : ∀ x, ‖get x‖ ≤ 1

def Test.zero : Test A E := ⟨fun _ => 0,0,fun _ _ _ => rfl,fun _ => by simp⟩

omit [InnerProductSpace ℝ E] in
theorem Test.meas [MeasurableSpace E] [Countable A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (h : Test A E) : Measurable h.get :=
  h.reads.meas

def Test.avg (h k : Test A E) : Test A E where
  get x := (2:ℝ)⁻¹ • (h.get x + k.get x)
  width := max h.width k.width
  reads := by
    intro x y eq
    dsimp only
    rw [h.reads x y (fun i hi a => eq i hi (by omega)),
      k.reads x y (fun i hi a => eq i hi (by omega))]
  bound := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
    linarith [norm_add_le (h.get x) (k.get x),h.bound x,k.bound x]

variable (g : A → E ≃ₗᵢ[ℝ] E)

def product (x : Path A) : ℕ → E ≃ₗᵢ[ℝ] E
  | 0 => LinearIsometryEquiv.refl ℝ E
  | n+1 => (g (x n)).trans (product x n)

@[simp] theorem product_zero (x : Path A) (v : E) : product g x 0 v = v := rfl
theorem product_succ (x : Path A) (n : ℕ) (v : E) :
    product g x (n+1) v = product g x n (g (x n) v) := rfl

theorem product_add (x : Path A) (m n : ℕ) (v : E) :
    product g x (m+n) v = product g x m (product g (shift m x) n v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp only [← Nat.add_assoc,product_succ,ih,shift,Nat.cast_add,add_comm (m:ℤ)]

theorem product_reads (n : ℕ) : Reads n (fun x => product g x n) := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro x y eq
    simp only [product,ih x y (fun i a b => eq i a (by omega)),eq n (by omega) (by omega)]

def roll (n : ℕ) (h : Test A E) : Test A E where
  get x := product g x n (h.get (shift n x))
  width := n + h.width
  reads := by
    intro x y eq
    dsimp only
    have he : product g x n = product g y n := product_reads g n x y (fun i a b => eq i a (by omega))
    rw [he]
    congr 1
    exact h.reads _ _ fun i a b => eq (i+n) (by omega) (by omega)
  bound x := by rw [LinearIsometryEquiv.norm_map]; exact h.bound _

theorem roll_add (m n : ℕ) (h : Test A E) (x : Path A) :
    (roll g (m+n) h).get x = (roll g m (roll g n h)).get x := by
  simp only [roll, product_add, Nat.cast_add,shift_add,Function.comp_apply]

theorem roll_avg (n : ℕ) (h k : Test A E) (x : Path A) :
    (roll g n (h.avg k)).get x =
      (2:ℝ)⁻¹ • ((roll g n h).get x + (roll g n k).get x) := by
  simp only [roll, Test.avg, map_smul, map_add]

end Bridge
end CutOverlaps.History.Junction
end

/-! Quadratic gain and strict concavity for arbitrary bounded targets. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]

structure Target (A E : Type*) [MeasurableSpace A] [NormedAddCommGroup E] [MeasurableSpace E] where
  get : Path A → E
  meas : Measurable get
  bound : ∀ x, ‖get x‖ ≤ 1

def gain (a b : E) : ℝ := 2 * ⟪a,b⟫ - ‖b‖^2

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem gain_avg (x y z : E) :
    4 * gain x ((2:ℝ)⁻¹ • (y + z)) = 2 * gain x y + 2 * gain x z + dist y z ^ 2 := by
  rw [dist_eq_norm, gain,gain,gain,inner_smul_right,inner_add_right,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  linarith only [parallelogram_law_with_norm ℝ y z]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem gain_bound {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : |gain a b| ≤ 3 := by
  have l := (abs_real_inner_le_norm a b).trans
    (mul_le_one₀ ha (norm_nonneg _) hb)
  have := abs_le.mp l
  unfold gain
  apply abs_le.mpr
  constructor <;> nlinarith [norm_nonneg b]

variable (p : Law A) (g : A → E ≃ₗᵢ[ℝ] E) (f : Target A E)

def score (h : Test A E) := ∫ x, gain (f.get x) (h.get x) ∂p.μ

theorem gain_int (h : Test A E) : Integrable (fun x => gain (f.get x) (h.get x)) p.μ := by
  apply (integrable_const (3:ℝ)).mono'
  · exact ((stronglyMeasurable_const.mul (f.meas.stronglyMeasurable.inner
      h.meas.stronglyMeasurable)).sub (h.meas.norm.pow_const 2).stronglyMeasurable).aestronglyMeasurable
  filter_upwards with x
  exact (Real.norm_eq_abs _).le.trans (gain_bound (f.bound x) (h.bound x))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [InnerProductSpace ℝ E]
  [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A] in
theorem dist_bound (h k : Test A E) (x : Path A) : dist (h.get x) (k.get x) ≤ 2 := by
  rw [dist_eq_norm]
  linarith [norm_sub_le (h.get x) (k.get x),h.bound x,k.bound x]

omit [InnerProductSpace ℝ E] in
theorem dist_int (h k : Test A E) :
    Integrable (fun x => dist (h.get x) (k.get x)^2) p.μ := by
  apply (integrable_const (4:ℝ)).mono' ((h.meas.dist k.meas).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [dist_bound h k x,dist_nonneg (x := h.get x) (y := k.get x)]

theorem score_bound (h : Test A E) : score p f h ≤ 3 := by
  have a := integral_mono (gain_int p f h) (integrable_const (3:ℝ))
    (fun x => (le_abs_self _).trans (gain_bound (f.bound x) (h.bound x)))
  simpa [score] using a

theorem score_avg (m : ℕ) (h k : Test A E) :
    4 * score p f (roll g m (h.avg k)) =
      2 * score p f (roll g m h) + 2 * score p f (roll g m k) +
      ∫ x, dist ((roll g m h).get x) ((roll g m k).get x)^2 ∂p.μ := by
  have a := gain_int p f (roll g m h)
  have b := gain_int p f (roll g m k)
  have both : Integrable (fun x => 2 * gain (f.get x) ((roll g m h).get x) +
      2 * gain (f.get x) ((roll g m k).get x)) p.μ := (a.const_mul 2).add (b.const_mul 2)
  unfold score
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (a.const_mul 2) (b.const_mul 2),
    ← integral_add both (dist_int p _ _)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [roll_avg]
    exact gain_avg _ _ _)

end Bridge
end CutOverlaps.History.Junction
end

/-! Two near-maximizers can be separated by any prescribed gap. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
variable (p : Law A) (g : A → E ≃ₗᵢ[ℝ] E) (f : Target A E)

def best (n : ℕ) := sSup (Set.range fun h => score p f (roll g n h))

theorem score_le (n : ℕ) (h : Test A E) :
    score p f (roll g n h) ≤ best p g f n := by
  refine le_csSup ⟨3,?_⟩ ⟨h,rfl⟩
  rintro _ ⟨u,rfl⟩
  exact score_bound p f _

omit [MeasurableSingletonClass A] [Countable A] [BorelSpace E] [SecondCountableTopology E] in
theorem near_best {t : ℝ} {n : ℕ} (lt : t < best p g f n) :
    ∃ h, t < score p f (roll g n h) := by
  unfold best at lt
  obtain ⟨_,⟨h,rfl⟩,hi⟩ := exists_lt_of_lt_csSup
    (s := Set.range (fun h => score p f (roll g n h))) ⟨_,Test.zero,rfl⟩ lt
  exact ⟨h,hi⟩

structure Pair (j : ℕ) (δ ε : ℝ) where
  first : Test A E
  n : ℕ
  last : Test A E
  gap : first.width + j ≤ n
  high : δ < score p f (roll g n last)
  small : (∫ x, dist (first.get x) ((roll g n last).get x)^2 ∂p.μ) ≤ ε

theorem spaced {δ ε : ℝ} (pos : 0 < ε)
    (many : ∀ n, ∃ h, δ < score p f (roll g n h)) (j : ℕ) :
    Nonempty (Pair p g f j δ ε) := by
  have good (n : ℕ) : δ < best p g f n := by
    obtain ⟨h,hi⟩ := many n
    exact hi.trans_le (score_le p g f n h)
  let s := sInf (Set.range (best p g f))
  have le (n : ℕ) : s ≤ best p g f n := by
    refine csInf_le ⟨δ,?_⟩ ⟨n,rfl⟩
    rintro _ ⟨m,rfl⟩
    exact (good m).le
  obtain ⟨_,⟨m,rfl⟩,low⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (best p g f))
    (show s < s + ε/8 by linarith)
  obtain ⟨h,ih⟩ := near_best p g f (n := m) (show s - ε/8 < best p g f m by linarith [le m])
  let d := h.width + j
  obtain ⟨k,ik⟩ := near_best p g f (n := m+d)
    (max_lt (good _) (show s - ε/8 < best p g f (m+d) by linarith [le (m+d)]))
  obtain ⟨hi,hk⟩ := max_lt_iff.mp ik
  refine ⟨roll g m h, m+d,k, ?_, hi, ?_⟩
  · simp only [roll,d,Nat.add_assoc,le_rfl]
  have he : roll g (m+d) k = roll g m (roll g d k) := by
    simp only [roll, product_add, Nat.cast_add,shift_add,Function.comp_apply,Nat.add_assoc]
  rw [he] at hk ⊢
  have x := score_avg p g f m h (roll g d k)
  linarith only [x,score_le p g f m (h.avg (roll g d k)),hk,ih,low]

end Bridge
end CutOverlaps.History.Junction
end

/-! Summable shifted errors give almost sure agreement. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge

def scale (j : ℕ) : ℝ := (1/2:ℝ)^j

theorem scale_pos (j : ℕ) : 0 < scale j := by unfold scale; positivity

theorem fast {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (d : ℕ → X → ℝ) (md : ∀ j, Measurable (d j)) (nn : ∀ j x, 0 ≤ d j x)
    (it : ∀ j, Integrable (fun x => d j x ^ 2) μ)
    (sm : ∀ j, (∫ x, d j x ^ 2 ∂μ) ≤ scale j ^ 2 * scale j)
    (a : ℕ → X → X) (h : ∀ j, MeasurePreserving (a j) μ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun j => d j (a j x)) atTop (𝓝 0) := by
  let bad := fun j => (a j) ⁻¹' {x | scale j ≤ d j x}
  have bound (j : ℕ) : μ.real (bad j) ≤ scale j := by
    have m : MeasurableSet {x | scale j ≤ d j x} := measurableSet_le measurable_const (md _)
    rw [show bad j = _ from rfl,measureReal_def,(h j).measure_preimage m.nullMeasurableSet]
    have e : {x | scale j ≤ d j x} = {x | scale j ^ 2 ≤ d j x ^ 2} := by
      ext x
      exact (sq_le_sq₀ (scale_pos j).le (nn j x)).symm
    rw [e]
    exact le_of_mul_le_mul_left
      ((mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        (it j) (scale j ^ 2)).trans (sm j)) (pow_pos (scale_pos _) _)
  have sum : Summable fun j => μ.real (bad j) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) bound
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have ok : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, x ∉ bad j := by
    apply ae_eventually_notMem
    have eq := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) sum
    simp only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at eq
    rw [←eq]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ok] with x hx
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto scale atTop (𝓝 0) from
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  · exact Eventually.of_forall fun j => nn j _
  exact hx.mono fun j hj => le_of_not_ge hj

end Bridge
end CutOverlaps.History.Junction
end

/-! Undoing a product up to the cut makes the earlier forecast a past reader. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]

variable (g : A → E ≃ₗᵢ[ℝ] E)

def unwind (n : ℕ) (h : Test A E) (x : Path A) :=
  if h.width ≤ n then (product g x n).symm (h.get x) else 0

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem unwind_reads (n : ℕ) (h : Test A E) : Reads n (unwind g n h) := by
  intro x y agree
  have eq : product g x n = product g y n := product_reads g n x y agree
  unfold unwind
  rw [eq]
  split
  · rw [h.reads x y (fun i a b => agree i a (by omega))]
  · rfl

def earlier (n : ℕ) (h : Test A E) := unwind g n h ∘ shift (-(n:ℤ))

omit [BorelSpace E] [SecondCountableTopology E] in
theorem earlier_m (n : ℕ) (h : Test A E) : Measurable (earlier g n h) :=
  (unwind_reads g n h).meas.comp (measurable_shift _)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem earlier_past (n : ℕ) (h : Test A E) (x y : Path A)
    (same : ∀ i : ℤ, i < 0 → x i = y i) : earlier g n h x = earlier g n h y :=
  unwind_reads g n h _ _ fun i _ b => same (i + -(n:ℤ)) (by omega)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem earlier_dist (m n i : ℕ) (sum : m+i = n) (h k : Test A E) (bound : h.width ≤ m)
    (x : Path A) :
    dist (earlier g m h x) ((roll g i k).get x) =
      dist (h.get (shift (-(m:ℤ)) x)) ((roll g n k).get (shift (-(m:ℤ)) x)) := by
  let y := shift (-(m:ℤ)) x
  have cancel : shift m y = x := by
    change (shift m ∘ shift (-(m:ℤ))) x = _
    rw [←shift_add,neg_add_cancel,shift_zero,id_eq]
  rw [←sum,roll_add]
  change dist (unwind g m h y) _ = dist (h.get y)
    (product g y m ((roll g i k).get (shift m y)))
  rw [cancel,unwind,if_pos bound,←(product g y m).isometry.dist_eq
    ((product g y m).symm (h.get y)) ((roll g i k).get x),
    LinearIsometryEquiv.apply_symm_apply]

end Bridge
end CutOverlaps.History.Junction
end

/-! All fixed prefixes transport the late forecasts to asymptotically deterministic vectors. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
variable {p : Law A} {g : A → E ≃ₗᵢ[ℝ] E} {f : Target A E} {δ : ℝ}

abbrev Series (p : Law A) (g : A → E ≃ₗᵢ[ℝ] E) (f : Target A E) (δ : ℝ) :=
  ∀ j : ℕ, Pair p g f j δ (scale j ^ 2 * scale j)

theorem Series.forces (D : Series p g f δ) (tr : CommonStates.Readout.Trivial p.pair) (i : ℕ) :
    ∃ c : ℕ → E, ∀ᵐ x ∂p.μ, Close c (fun j => (roll g i (D j).last).get x) := by
  let m := fun j => (D j).n - i
  let R := fun j => roll g (D j).n (D j).last
  let d := fun j x => dist ((D j).first.get x) ((R j).get x)
  apply deterministic p tr (u := fun j => earlier g (m j) (D j).first)
    (fun j => earlier_m _ _ _) (fun j => (roll g i (D j).last).meas)
    (fun j => earlier_past _ _ _) (fun j x y eq => (roll g i (D j).last).reads x y
      (fun k hk _ => eq k hk))
  have a := fast p.μ d (fun j => (D j).first.meas.dist (R j).meas) (fun _ _ => dist_nonneg)
    (fun j => dist_int p _ _) (fun j => (D j).small) _ (fun j => p.moves_back (m j))
  filter_upwards [a] with x hx
  refine hx.congr' ?_
  filter_upwards [eventually_ge_atTop i] with j hj
  have gap := (D j).gap
  exact (earlier_dist g (m j) (D j).n i (by unfold m; omega) (D j).first (D j).last
    (by unfold m; omega) x).symm

end Bridge
end CutOverlaps.History.Junction
end

/-! A vector whose products are a.s. constant cannot distinguish any two words of equal length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
variable {p : Law A} {g : A → E ≃ₗᵢ[ℝ] E} {f : Target A E} {δ : ℝ}

def Blind (g : A → E ≃ₗᵢ[ℝ] E) (v : E) := ∀ i, ∃ w, ∀ x, product g x i v = w
def AllLetters (p : Law A) := ∀ a, p.μ {x | x 0 = a} ≠ 0

omit [MeasurableSingletonClass A] [Countable A] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem blind_of_ae (pos : AllLetters p) {v : E}
    (h : ∀ i, ∃ w, ∀ᵐ x ∂p.μ, product g x i v = w) : Blind g v := by
  intro i
  induction i with
  | zero => exact ⟨v,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨w,hw⟩ := ih
    obtain ⟨u,hu⟩ := h (i+1)
    have first (x : Path A) : product g x (i+1) v = g (x 0) w := by
      rw [Nat.add_comm i 1,product_add,hw]
      rfl
    refine ⟨u,fun x => ?_⟩
    rw [first]
    by_contra ne
    apply pos (x 0)
    refine measure_mono_null ?_ (ae_iff.mp hu)
    intro y hyx hy
    rw [first, show y 0 = x 0 from hyx] at hy
    exact ne hy

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [InnerProductSpace ℝ E] in
theorem Close.replace {u v : ℕ → E} {b : E} {φ : ℕ → ℕ} (h : Close u v)
    (inc : StrictMono φ) (lim : Tendsto (u ∘ φ) atTop (𝓝 b)) :
    Tendsto (v ∘ φ) atTop (𝓝 b) := by
  have a : Close (v ∘ φ) (u ∘ φ) := h.symm.comp inc.tendsto_atTop
  exact tendsto_iff_dist_tendsto_zero.mpr (a.trans
    (show Close (u ∘ φ) (fun _ => b) from tendsto_iff_dist_tendsto_zero.mp lim))

theorem Series.vector [ProperSpace E] (D : Series p g f δ) (tr : CommonStates.Readout.Trivial p.pair)
    (pos : AllLetters p) :
    ∃ b : E, ‖b‖ ≤ 1 ∧ Blind g b ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ x ∂p.μ, Tendsto (fun j => (D (φ j)).last.get x) atTop (𝓝 b) := by
  obtain ⟨c,hc⟩ := D.forces tr 0
  simp only [roll,product_zero,Nat.cast_zero,shift_zero,id_eq] at hc
  obtain ⟨x,hx⟩ := hc.exists
  obtain ⟨b,hb,φ,inc,lim⟩ := (isCompact_closedBall (0:E) 1).tendsto_subseq
    (x := fun j => (D j).last.get x) (fun n => by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (D n).last.bound _)
  have cv := hx.symm.replace inc lim
  have ae : ∀ᵐ y ∂p.μ, Tendsto (fun j => (D (φ j)).last.get y) atTop (𝓝 b) :=
    hc.mono fun _ h => h.replace inc cv
  rw [Metric.mem_closedBall,dist_zero_right] at hb
  refine ⟨b,hb,blind_of_ae pos ?_,φ,inc,ae⟩
  intro i
  obtain ⟨d,hd⟩ := D.forces tr i
  have uni : ∀ᵐ y ∂p.μ, Tendsto (d ∘ φ) atTop (𝓝 (product g y i b)) := by
    filter_upwards [hd,(p.moves i).quasiMeasurePreserving.ae ae] with y hy l
    exact hy.symm.replace inc ((product g y i).continuous.continuousAt.tendsto.comp l)
  obtain ⟨y,hy⟩ := uni.exists
  exact ⟨_,uni.mono fun _ h => tendsto_nhds_unique h hy⟩

end Bridge
end CutOverlaps.History.Junction
end

/-! An initial target detects only vectors carried deterministically at every length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Bridge
open scoped RealInnerProductSpace
variable {A E : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E]
variable {p : Law A} {g : A → E ≃ₗᵢ[ℝ] E} {f : Target A E} {δ : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Countable A]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Blind.moves {b w : E} (hb : Blind g b) (n : ℕ) (hw : ∀ x, product g x n b = w) :
    Blind g w := by
  intro i
  obtain ⟨u,hu⟩ := hb (i+n)
  refine ⟨u,fun x => ?_⟩
  simpa only [product_add,hw] using hu x

def Centered (p : Law A) (g : A → E ≃ₗᵢ[ℝ] E) (f : Target A E) :=
  ∀ b, Blind g b → (∫ x, ⟪f.get x,b⟫ ∂p.μ) = 0

omit [MeasurableSingletonClass A] [Countable A] in
theorem scalar_int (p : Law A) (f : Target A E) (b : E) :
    Integrable (fun x => ⟪f.get x,b⟫) p.μ := by
  refine (integrable_const ‖b‖).mono'
    (f.meas.stronglyMeasurable.inner stronglyMeasurable_const).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (f.bound _))

omit [InnerProductSpace ℝ E] in
theorem miss_int (p : Law A) (h : Test A E) (b : E) :
    Integrable (fun x => dist (h.get x) b) p.μ := by
  refine (integrable_const (1+‖b‖)).mono'
    (h.meas.dist measurable_const).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg dist_nonneg,dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add_left (h.bound _) _)

theorem score_control (hc : Centered p g f) {b : E} (hb : Blind g b)
    (n : ℕ) (h : Test A E) :
    score p f (roll g n h) ≤ 2 * (∫ x, dist (h.get x) b ∂p.μ) := by
  obtain ⟨w,hw⟩ := hb n
  have first := scalar_int p f w
  have m := (p.moves n)
  have last : Integrable (fun x => dist (h.get (shift n x)) b) p.μ :=
    m.integrable_comp_of_integrable (miss_int p h b)
  have shift_cost : (∫ x, dist (h.get (shift n x)) b ∂p.μ) =
      (∫ x, dist (h.get x) b ∂p.μ) := by
    have e := integral_map m.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x => dist (h.get x) b) (p.μ.map (shift n)) from
        (h.meas.dist measurable_const).aestronglyMeasurable)
    rw [m.map_eq] at e
    exact e.symm
  rw [←shift_cost,←zero_add (∫ x, dist (h.get (shift n x)) b ∂p.μ),
    ←hc w (hb.moves n hw),←integral_add first last,←integral_const_mul]
  refine integral_mono (gain_int p f _) ((first.add last).const_mul 2) ?_
  intro x
  have cost : dist ((roll g n h).get x) w = dist (h.get (shift n x)) b := by
    rw [←hw x]
    exact (product g x n).isometry.dist_eq _ _
  have le := (le_abs_self _).trans ((abs_real_inner_le_norm (f.get x)
    ((roll g n h).get x - w)).trans (mul_le_of_le_one_left (norm_nonneg _) (f.bound x)))
  rw [inner_sub_right, ← dist_eq_norm,cost] at le
  change gain _ _ ≤ 2 * (⟪f.get x,w⟫ + dist (h.get (shift n x)) b)
  unfold gain
  linarith [sq_nonneg ‖(roll g n h).get x‖]

end Bridge
end CutOverlaps.History.Junction
end
