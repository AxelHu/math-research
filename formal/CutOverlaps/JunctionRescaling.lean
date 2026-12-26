import CutOverlaps.JunctionMapRate

/-! Identification of the countable exact-map rate with the
conditional original-time quotient rate. We convert from internal
binary information to natural logarithms at both interfaces. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Similarities
variable (S : Similarities A E)

variable [FiniteDimensional ℝ E] [BorelSpace E]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

def atlas (p : Law A) : Atlas p S.Y S.f :=
  (geometry p S.code S.measurable).1

def scheme (V : Family p S.Y S.f) : Scheme p E :=
  ⟨S.Y,S.f,V.val,S.atlas p,V.property⟩

omit [Nonempty A] in
theorem observe_trip (hs : s ∈ p.active) (V : Family p S.Y S.f) (k : ℕ)
    (x y : Path (Trip p s)) :
    (S.onTrips p s).observable (Trip.induced hs) (V.val s) k x =
      (S.onTrips p s).observable (Trip.induced hs) (V.val s) k y ↔
    (S.scheme V).returned s k x = (S.scheme V).returned s k y := by
  rw [observe_eq,trip_carrier _ hs,Scheme.returned_iff,Scheme.same_iff]
  simp only [agrees,expand_product]
  rfl

omit [Nonempty A] in
theorem entropy_trip (hs : s ∈ p.active) (V : Family p S.Y S.f) (k : ℕ) :
    (S.onTrips p s).entropy (Trip.induced hs) (V.val s) k =
      (S.scheme V).returnH hs k * Real.log 2 := by
  have eq : Report.info (Trip.induced hs).μ
      ((S.onTrips p s).observable (Trip.induced hs) (V.val s) k) =
      Report.info (Trip.induced hs).μ ((S.scheme V).returned s k) := by
    funext x
    simp only [Report.info,Report.mass,Report.fibre,S.observe_trip hs V k]
  simp only [entropy,Report.H,eq,Scheme.returnH]

def rate (V : Family p S.Y S.f) := (S.scheme V).rate * Real.log 2

theorem trip_limit (hs : s ∈ p.active) (V : Family p S.Y S.f) :
    Tendsto (fun k : ℕ => (S.onTrips p s).entropy (Trip.induced hs) (V.val s) k / k)
      atTop (𝓝 (S.rate V * Trip.scale p s)) := by
  simp only [S.entropy_trip hs V,rate,mul_div_right_comm _ (Real.log 2),
    mul_right_comm _ (Real.log 2)]
  exact ((S.scheme V).return_rate hs).mul_const _

theorem speed_eq (hs : s ∈ p.active) (V : Family p S.Y S.f) :
    (S.onTrips p s).speed (Trip.induced hs) (V.val s) =
    S.rate V * Trip.scale p s := (S.trip_limit hs V).limUnder_eq

theorem ordinary_price (hs : s ∈ p.active) (V : Family p S.Y S.f) :
    (S.onTrips p s).speed (Trip.induced hs) (V.val s) /
      Trip.chi (Trip.induced hs) (S.onTrips p s).ρ = S.rate V / Trip.chi p S.ρ := by
  change _ / Trip.chi (Trip.induced hs) (Trip.ratio S.ρ) = _
  rw [S.speed_eq hs V,(Trip.lyapunov hs S.pos S.small).2,
    mul_div_mul_right _ _ (Trip.scale_pos hs).ne']

end Similarities

end CutOverlaps.History.Junction
end

/-! Countable data for the one-state argument. A raw alphabet is
identified with a finite ordinal, with an injective coding by
nonempty words and finite mean length. No entropy, rate or local
dimension conclusion occurs among these hypotheses. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [Countable A] [MeasurableSingletonClass A] {S : Similarities A E}

def letter (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] :
    Report (Path A) A := Report.point (measurable_pi_apply 0)

def Similarities.bounded (S : Similarities A E) :=
  ∃ R : ℝ, 0 < R ∧ ∀ x, ‖S.Y x‖ ≤ R

structure WordCode (p : Law A) (S : Similarities A E) (N : ℕ) where
  word : A → List (Fin N)
  ratio : Fin N → ℝ
  injective : Function.Injective word
  long : ∀ a, 0 < (word a).length
  pos : ∀ i, 0 < ratio i
  small : ∀ i, ratio i < 1
  product : ∀ a, S.ρ a = Trip.factor ratio (word a)
  moment : Integrable (fun x => ((word (x 0)).length : ℝ)) p.μ

structure IntegrableWords (p : Law A) (S : Similarities A E) : Prop where
  trivial : CommonStates.Readout.Trivial p.pair
  positive : ∀ a, p.μ {x | x 0 = a} ≠ 0
  bounded : S.bounded
  raw : ∃ N, 0 < N ∧ Nonempty (WordCode p S N)

namespace Similarities

variable {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] [Fintype B]
    [Nonempty B] {q : Law B} (U : Similarities B E)

def rawTrips (hs : s ∈ q.active) :
    WordCode (Trip.induced hs) (U.onTrips q s) (Fintype.card B) where
  word a := a.word.map (Fintype.equivFin B)
  ratio i := U.ρ ((Fintype.equivFin B).symm i)
  injective := by
    intro a b e
    apply Trip.ext
    simpa only [List.map_map,Equiv.symm_comp_self,List.map_id_fun] using
      congrArg (List.map (Fintype.equivFin B).symm) e
  long a := by rw [List.length_map]; exact a.occurs.1
  pos _ := U.pos _
  small _ := U.small _
  product a := by
    change Trip.factor U.ρ a.word = _
    simp only [Trip.factor,List.map_map,Function.comp_def,Equiv.symm_apply_apply]
  moment := by
    simp only [List.length_map]
    exact Trip.length_int hs

theorem returns (hs : s ∈ q.active) (bd : U.bounded) :
    IntegrableWords (Trip.induced hs) (U.onTrips q s) := by
  obtain ⟨R,r,h⟩ := bd
  exact ⟨Trip.trivial hs,Trip.full hs,⟨R,r,fun x => h _⟩,
    ⟨_,Fintype.card_pos,⟨U.rawTrips hs⟩⟩⟩

end Similarities

end CutOverlaps.History.Junction
end

/-! The entire set of eligible scores is preserved under restriction
to any positive common state. This includes the inclusion constraint
above an arbitrary given compatible family. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Similarities
variable (S : Similarities A E)

open Module

def dimension (T : Submodule ℝ E) := (finrank ℝ T : ℝ)

variable [Countable A] [MeasurableSingletonClass A]

def ordinary (p : Law A) (V : Submodule ℝ E) : Set ℝ :=
  {x | ∃ T, V ≤ T ∧ S.stable p T ∧
    dimension T - dimension V + S.speed p T / Trip.chi p S.ρ = x}

end Similarities
namespace Similarities
variable (S : Similarities A E) [FiniteDimensional ℝ E] [BorelSpace E]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

def scores (V : Family p S.Y S.f) (s : ℕ) : Set ℝ :=
  {x | ∃ T : Family p S.Y S.f, V ≤ T ∧
    dimension (T.val s) - dimension (V.val s) + S.rate T / Trip.chi p S.ρ = x}

omit [Nonempty A] in
theorem common_scores (V : Family p S.Y S.f) (hs : s ∈ p.active) (ht : t ∈ p.active) :
    S.scores V s = S.scores V t := by
  ext x
  simp only [scores,mem_setOf_eq,dimension]
  apply exists_congr
  intro T
  rw [T.property.constant_rank hs ht,V.property.constant_rank hs ht]

theorem scores_eq (hs : s ∈ p.active) (V : Family p S.Y S.f) :
    (S.onTrips p s).ordinary (Trip.induced hs) (V.val s) = S.scores V s := by
  ext x
  constructor
  · rintro ⟨T,le,st,e⟩
    obtain ⟨W,h⟩ := evaluate_surjective (S.atlas p) hs
      ⟨T,(S.trip_plane hs T).mp st⟩
    have hw : W.val s = T := congrArg Subtype.val h
    subst T
    exact ⟨W,(V.property.compare W.property hs).mp le,
      by rw [←S.ordinary_price hs W]; exact e⟩
  rintro ⟨W,le,e⟩
  refine ⟨W.val s,show V.val s ≤ W.val s from (show V.val ≤ W.val from le) s,
    (S.trip_plane hs _).mpr (evaluate s hs W).property,?_⟩
  rwa [S.ordinary_price hs W]

end Similarities

end CutOverlaps.History.Junction
end

/-! The single-word cost and the clock require only the first moment
of the original length. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

variable [Countable A] [MeasurableSingletonClass A] {S : Similarities A E}

namespace IntegrableWords
variable {N : ℕ} (d : IntegrableWords p S)

include d

theorem paid : Report.FiniteCost p.μ (letter A) := by
  obtain ⟨n,pos,⟨b⟩⟩ := d.raw
  haveI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  have c := (Report.word_price ((letter A).post b.word) b.moment).1
  exact (Report.finer (Y := letter A) c (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ h => b.injective h)).1

omit d [Countable A] [MeasurableSingletonClass A] in
theorem linear_loss (b : WordCode p S N) (a : A) :
    -Real.log (S.ρ a) ≤ (∑ i, |Real.log (b.ratio i)|) * (b.word a).length := by
  rw [b.product]
  induction b.word a with
  | nil => simp [Trip.factor]
  | cons i w ih =>
    change -Real.log (b.ratio i * Trip.factor b.ratio w) ≤ _
    rw [Real.log_mul (b.pos i).ne' (Trip.factor_pos b.pos w).ne',neg_add,
      List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,add_comm]
    exact add_le_add ih ((neg_le_abs _).trans
      (Finset.single_le_sum (f := fun i => |Real.log (b.ratio i)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))

theorem clock : Integrable (fun x => -Real.log (S.ρ (x 0))) p.μ := by
  obtain ⟨_,_,⟨b⟩⟩ := d.raw
  refine (b.moment.const_mul (∑ i, |Real.log (b.ratio i)|)).mono_nonneg
    (((measurable_of_countable (fun i => -Real.log (S.ρ i))).comp
      (measurable_pi_apply 0)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => (neg_pos.mpr (Real.log_neg (S.pos _) (S.small _))).le)
    (Eventually.of_forall fun x => linear_loss b (x 0))

theorem positive_chi : 0 < Trip.chi p S.ρ := by
  have h (x : Path A) : 0 < -Real.log (S.ρ (x 0)) :=
    neg_pos.mpr (Real.log_neg (S.pos _) (S.small _))
  apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le) d.clock).mpr
  have e : Function.support (fun x : Path A => -Real.log (S.ρ (x 0))) = univ :=
    Set.eq_univ_of_forall fun x => (h x).ne'
  rw [e,measure_univ]
  exact one_pos

omit [Countable A] [MeasurableSingletonClass A] in
theorem uniform : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ a, S.ρ a ≤ r := by
  obtain ⟨n,pos,⟨b⟩⟩ := d.raw
  haveI : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ b.ratio Finset.univ_nonempty
  refine ⟨_,b.pos i,b.small i,fun a => ?_⟩
  rw [b.product]
  have h := b.long a
  cases e : b.word a with
  | nil => rw [e] at h; exact False.elim (lt_irrefl _ h)
  | cons j w =>
    have u : Trip.factor b.ratio w ≤ 1 := by
      by_cases e : w = []
      · rw [e]; exact le_rfl
      exact (Trip.factor_small b.pos b.small _ (List.length_pos_iff.mpr e)).le
    exact (mul_le_of_le_one_right (b.pos j).le u).trans (hi j (Finset.mem_univ j))

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Word-scale radii and their logarithmic time. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace Similarities
variable (S : Similarities A E)

def radius (R : ℝ) (w : List A) := R * Trip.factor S.ρ w

def depth (R : ℝ) (n : ℕ) (x : Path A) := S.radius R (chunk n x)

def loss (x : Path A) := -Real.log (S.ρ (x 0))

theorem radius_pos {R : ℝ} (pos : 0 < R) (w : List A) : 0 < S.radius R w :=
  mul_pos pos (Trip.factor_pos S.pos _)

theorem radius_small {R : ℝ} (pos : 0 < R) (w : List A) : S.radius R w ≤ R := by
  by_cases e : w = []
  · simp [e,radius,Trip.factor]
  exact mul_le_of_le_one_right pos.le
    (Trip.factor_small S.pos S.small _ (List.length_pos_iff.mpr e)).le

theorem radius_exp {R r : ℝ} (pos : 0 < R) (h : ∀ a, S.ρ a ≤ r) (w : List A) :
    S.radius R w ≤ R * r^w.length := by
  apply mul_le_mul_of_nonneg_left _ pos.le
  induction w with
  | nil => exact le_of_eq (by simp [Trip.factor])
  | cons a w ih =>
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (h a) ih (Trip.factor_pos S.pos w).le ((S.pos a).le.trans (h a))

theorem depth_step (R : ℝ) (n : ℕ) (x : Path A) :
    S.depth R (n+1) x = S.ρ (x 0) * S.depth R n (shift 1 x) := by
  rw [depth,Nat.add_comm,chunk_add,chunk_one,Nat.cast_one]
  exact mul_left_comm R (S.ρ (x 0)) _

theorem loss_pos (x : Path A) : 0 < S.loss x :=
  neg_pos.mpr (Real.log_neg (S.pos _) (S.small _))

theorem log_depth {R : ℝ} (pos : 0 < R) (n : ℕ) (x : Path A) :
    -Real.log (S.depth R n x) = Drift.total (shift 1) S.loss n x - Real.log R := by
  induction n generalizing x with
  | zero => simp [depth,chunk,radius,Trip.factor,Drift.total]
  | succ n ih =>
    rw [depth_step,Real.log_mul (S.pos _).ne'
      (show S.depth R n (shift 1 x) ≠ 0 from (S.radius_pos pos _).ne'),neg_add,ih,Drift.step]
    unfold loss
    ring

variable [Countable A] [MeasurableSingletonClass A]

theorem loss_m : Measurable S.loss :=
  (measurable_of_countable (fun a => -Real.log (S.ρ a))).comp (measurable_pi_apply _)

omit [Countable A] [MeasurableSingletonClass A] in
theorem shrinking (d : IntegrableWords p S) {R : ℝ} (pos : 0 < R) :
    Tendsto (S.radius R) (comap List.length atTop) (𝓝[>] 0) := by
  obtain ⟨r,pr,sm,h⟩ := d.uniform
  have l := ((tendsto_pow_atTop_nhds_zero_of_lt_one pr.le sm).const_mul R).comp
    (tendsto_comap (f := List.length (α := A)) (x := atTop))
  rw [mul_zero] at l
  exact tendsto_nhdsWithin_iff.mpr ⟨squeeze_zero (fun w => (S.radius_pos pos w).le)
    (S.radius_exp pos h) l,Eventually.of_forall (S.radius_pos pos)⟩

end Similarities

end CutOverlaps.History.Junction
end

/-! A metric factor is a genuine causal point observable with the
given contraction rule along each symbol. This includes a quotient
realized as an orthogonal projection in the original Euclidean space. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

structure MetricFactor (S : Similarities A E) (F : Path A → E) : Prop where
  measurable : Measurable F
  causal : Causal F
  bound : ∃ R : ℝ, 0 < R ∧ ∀ x y, dist (F x) (F y) ≤ R
  step : ∀ x y, x 0 = y 0 →
    dist (F x) (F y) = S.ρ (x 0) * dist (F (shift 1 x)) (F (shift 1 y))

def Finer (F G : Path A → E) := ∀ x y, F x = F y → G x = G y

def signal (F : Path A → E) (x : Path A) := (past x,F x)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem signal_m (m : Measurable F) : Measurable (signal F) :=
  past_m.prodMk m

namespace MetricFactor

theorem full (bd : S.bounded) : MetricFactor S S.Y := by
  obtain ⟨R,pos,h⟩ := bd
  refine ⟨S.measurable,S.causal,⟨R+R,add_pos pos pos,fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (h x) (h y))⟩,?_⟩
  intro x y e
  rw [S.code x,S.code y,←e,S.similarity]

theorem zero (S : Similarities A E) : MetricFactor S (fun _ => 0) :=
  ⟨measurable_const,fun _ _ _ => rfl,⟨1,one_pos,fun _ _ => by simp⟩,fun _ _ _ => by simp⟩

theorem equal_next (h : MetricFactor S F) (x y : Path A) (e : x 0 = y 0) :
    F x = F y ↔ F (shift 1 x) = F (shift 1 y) := by
  rw [←dist_eq_zero,h.step x y e,mul_eq_zero,or_iff_right (S.pos _).ne',dist_eq_zero]

omit [MeasurableSpace A] in
theorem past_next (x y : Path A) : past (shift 1 x) = past (shift 1 y) ↔
    past x = past y ∧ x 0 = y 0 := by
  constructor
  · intro e
    have h : ∀ i : ℕ, x (-(i:ℤ)) = y (-(i:ℤ)) := by
      intro i
      simpa [past,CommonStates.Process.cut,shift] using congrFun e i
    refine ⟨?_,by simpa using h 0⟩
    funext i
    simpa [past,CommonStates.Process.cut,sub_eq_add_neg,add_comm] using h (i+1)
  rintro ⟨e,l⟩
  funext i
  cases i with
  | zero => simpa [past,CommonStates.Process.cut,shift] using l
  | succ i =>
    simpa [past,CommonStates.Process.cut,shift,sub_eq_add_neg,add_comm] using congrFun e i

theorem transition (h : MetricFactor S F) (x y : Path A) :
    signal F (shift 1 x) = signal F (shift 1 y) ↔ signal F x = signal F y ∧ x 0 = y 0 := by
  simp only [signal,Prod.mk.injEq,past_next]
  exact ⟨fun e => ⟨⟨e.1.1,(h.equal_next _ _ e.1.2).mpr e.2⟩,e.1.2⟩,
    fun e => ⟨⟨e.1.1,e.2⟩,(h.equal_next _ _ e.2).mp e.1.2⟩⟩

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

instance signal_eq : MeasurableEq (Stream A × E) := by
  letI := upgradeStandardBorel (Stream A)
  infer_instance

def rows (p : Law A) (h : MetricFactor S F) : Conditional p.μ (signal F) :=
  Conditional.given p.μ (signal_m h.measurable)

def uncertainty (p : Law A) (h : MetricFactor S F) := (rows p h).entropy (letter A)

end MetricFactor

end CutOverlaps.History.Junction
end

/-! Comparing the natural random depth with deterministic dyadic
scales. Two nearby linear time changes suffice, without any moment
assumption on the overshoot of a renewal time. -/

noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density
open Components Angles Cells Phase

variable {u r : ℕ → ℝ} {v a c : ℝ}

def index (a : ℝ) (k : ℕ) := ⌊k*a⌋₊

theorem rescale (h : Tendsto (fun n => u n / n) atTop (𝓝 v)) (pa : 0 < a) :
    Tendsto (fun k : ℕ => u (index a k) / k) atTop (𝓝 (v*a)) := by
  have t : Tendsto (index a) atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const pa)
  have f := (tendsto_nat_floor_div_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const pa)).mul_const a
  rw [one_mul] at f
  apply ((h.comp t).mul f).congr'
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with k hk
  change u (index a k) / index a k * ((index a k:ℝ) / (k*a) * a) = _
  rw [←div_div,div_mul_cancel₀ _ pa.ne',←mul_div_assoc,div_mul_cancel₀ _
    (Nat.cast_pos (α := ℝ) |>.mpr hk).ne']

theorem before (l : Tendsto (fun n => bits (r n) / n) atTop (𝓝 c))
    (pr : ∀ n, 0 < r n) (pc : 0 < c) (pa : 0 < a) (lt : a < c⁻¹) :
    ∀ᶠ k in atTop, period k ≤ r (index a k) := by
  have e := (mul_lt_mul_of_pos_left lt pc).trans_eq (mul_inv_cancel₀ pc.ne')
  filter_upwards [(rescale (u := fun n => bits (r n)) l pa).eventually_lt_const e,
    eventually_gt_atTop (0:ℕ)] with k hk pk
  apply (Ball.order (period_pos k) (pr _)).mp
  rw [period,bits_tolerance]
  simpa only [one_mul] using ((div_lt_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr pk)).mp hk).le

theorem after (l : Tendsto (fun n => bits (r n) / n) atTop (𝓝 c))
    (pc : 0 < c) (pa : 0 < a) (lt : c⁻¹ < a) :
    ∀ᶠ k in atTop, r (index a k) < period k := by
  have e := (mul_inv_cancel₀ pc.ne').symm.trans_lt (mul_lt_mul_of_pos_left lt pc)
  filter_upwards [(rescale (u := fun n => bits (r n)) l pa).eventually_const_lt e,
    eventually_gt_atTop (0:ℕ)] with k hk pk
  by_contra! bad
  have ub := Report.bits_le (period_pos _) bad
  rw [period,bits_tolerance] at ub
  exact ((lt_div_iff₀ (Nat.cast_pos (α := ℝ) |>.mpr pk)).mp hk).not_ge
    (by rw [one_mul]; exact ub)

end Density

end CutOverlaps.History.Junction
end

/-! After fixing the next letter, the remaining conditional mass
is the shifted mass at the enlarged radius. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

include h

theorem zoom : ∀ᵐ x ∂p.μ, ∀ r : ℝ,
    (rows p b).part (letter A) F x (S.ρ (x 0) * r) =
    (rows p b).probability (letter A) x * (rows p b).whole F (shift 1 x) r := by
  have bw : MeasurePreserving (shift (-1)) p.μ p.μ := by simpa using p.moves_back 1
  have fw := p.erg.toMeasurePreserving
  have rt : Function.RightInverse (shift (-1)) (shift 1 : Path A → _) := by
    intro x
    simp [add_at]
  let K := rows p b
  let L := K.advance (signal_m b.measurable) fw bw rt
  have up := K.update L (a := fun x => x 0) (letter A).fibre_m b.transition
  filter_upwards [up,L.fibre] with x hx sx
  intro r
  let C := {y | dist (F y) (F x) ≤ S.ρ (x 0) * r}
  have mc : MeasurableSet C := measurableSet_le
    (h.measurable.dist measurable_const) measurable_const
  change K.row x (C ∩ {y | y 0 = x 0}) =
    K.row x {y | y 0 = x 0} * K.row (shift 1 x) {y | dist (F y) (F (shift 1 x)) ≤ r}
  rw [←Measure.restrict_apply mc,hx,Measure.smul_apply,smul_eq_mul]
  congr 1
  let D := {y | dist (F y) (F (shift 1 x)) ≤ r}
  have md : MeasurableSet D := measurableSet_le
    (h.measurable.dist measurable_const) measurable_const
  calc
    _ = L.row x (shift 1 ⁻¹' D) := by
      apply measure_congr
      filter_upwards [sx] with y hy
      have e := ((b.transition y x).mp hy).2
      apply propext
      change dist (F y) (F x) ≤ _ ↔ dist (F (shift 1 y)) _ ≤ _
      rw [h.step _ _ e,e,mul_le_mul_iff_right₀ (S.pos _)]
    _ = K.row (shift 1 x) D := by
      unfold L Conditional.advance
      rw [Kernel.comap_apply,Kernel.map_apply _ bw.measurable,
        Measure.map_apply bw.measurable (fw.measurable md)]
      congr 1
      ext y
      simp only [mem_preimage,rt y]

theorem live {R : ℝ} (pos : 0 < R) : ∀ᵐ x ∂p.μ, ∀ n,
    0 < (rows p b).part (letter A) F x (S.depth R n x) := by
  filter_upwards [ae_all_iff.mpr fun w => (rows p b).live (letter A)
    h.measurable _ (S.radius_pos pos w)] with x hx
  exact fun n => hx (chunk n x)

end MetricFactor

end CutOverlaps.History.Junction
end

/-! From rates of closed-ball mass and radius to the exact
open-ball exponent at dyadic scales. -/

noncomputable section
open Set MeasureTheory Metric Filter Topology
open scoped Classical
namespace CutOverlaps.History.Junction
namespace Density
open Components Angles Cells Phase

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {x : X} {r : ℕ → ℝ} {c v : ℝ}

theorem interpolate (pr : ∀ n, 0 < r n) (pc : 0 < c)
    (s : Tendsto r atTop (𝓝 0))
    (l : Tendsto (fun n => bits (r n) / n) atTop (𝓝 c))
    (pos : ∀ n, 0 < ν.real (closedBall x (r n)))
    (q : Tendsto (fun n => bits (ν.real (closedBall x (r n))) / n) atTop (𝓝 v)) :
    Ball.Dyadic ν (v/c) x := by
  have live (k) : 0 < ν.real (ball x (period k)) := by
    obtain ⟨n,hn⟩ := (s.eventually_lt_const (period_pos k)).exists
    exact (pos n).trans_le (measureReal_mono (closedBall_subset_ball hn))
  refine ⟨live,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro t low
    have lft : Tendsto (fun a => v*a) (𝓝[<] c⁻¹) (𝓝 (v/c)) := by
      rw [div_eq_mul_inv]
      exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul v)
    obtain ⟨a,ha,pa,la⟩ := ((lft.eventually_const_lt low).and
      (show ∀ᶠ a in 𝓝[<] c⁻¹, 0 < a ∧ a < c⁻¹ from Ioo_mem_nhdsLT (inv_pos.mpr pc))).exists
    filter_upwards [before l pr pc pa la,(rescale (u := fun n => bits
      (ν.real (closedBall x (r n)))) q pa).eventually_const_lt ha] with k hk paid
    apply paid.trans_le
    exact div_le_div_of_nonneg_right (Report.bits_le (live k) (measureReal_mono
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hk)))) (Nat.cast_nonneg _)
  intro t high
  have rgt : Tendsto (fun a => v*a) (𝓝[>] c⁻¹) (𝓝 (v/c)) := by
    rw [div_eq_mul_inv]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.const_mul v)
  obtain ⟨a,ha,la⟩ := ((rgt.eventually_lt_const high).and
    (show ∀ᶠ a in 𝓝[>] c⁻¹, c⁻¹ < a from self_mem_nhdsWithin)).exists
  have pa := (inv_pos.mpr pc).trans la
  filter_upwards [after l pc pa la,(rescale (u := fun n => bits
    (ν.real (closedBall x (r n)))) q pa).eventually_lt_const ha] with k hk paid
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (Report.bits_le (pos _)
    (measureReal_mono (closedBall_subset_ball hk))) (Nat.cast_nonneg _)) paid

end Density

end CutOverlaps.History.Junction
end

/-! Exact logarithmic telescoping along a random ball scale. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {F G : Path A → E}

namespace MetricFactor

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]
    [BorelSpace E] [FiniteDimensional ℝ E]

variable (p : Law A) (h : MetricFactor S F) (b : MetricFactor S G)

def fee (F : Path A → E) (R : ℝ) (n : ℕ) (x : Path A) :=
  bits ((rows p b).whole F x (S.depth R n x)).toReal

def fluctuation (R : ℝ) (n : ℕ) (x : Path A) :=
  (rows p b).localInfo (letter A) F x (S.depth R n x) - (rows p h).surprise (letter A) x

theorem fee_zero {R : ℝ} (bd : ∀ x y, dist (F x) (F y) ≤ R) (x : Path A) :
    fee p b F R 0 x = 0 := by
  have eq : {y | dist (F y) (F x) ≤ R} = univ := Set.eq_univ_of_forall fun y => bd y x
  simp [fee,Conditional.whole,Similarities.depth,Similarities.radius,chunk,Trip.factor,eq,bits]

theorem formula {R : ℝ} (pos : 0 < R) : ∀ᵐ x ∂p.μ, ∀ n,
    fee p b F R (n+1) x = fee p b F R n (shift 1 x) +
      (rows p b).surprise (letter A) x - (rows p h).surprise (letter A) x -
      fluctuation p h b R (n+1) x := by
  let K := rows p b
  let a := letter A
  filter_upwards [zoom p h b,live p h b pos,K.positive a] with x zx lx px
  intro n
  let r := S.depth R (n+1) x
  let u := S.depth R n (shift 1 x)
  have e : K.part a F x r = K.probability a x * K.whole F (shift 1 x) u := by
    unfold r
    rw [S.depth_step]
    exact zx u
  have pp : 0 < (K.part a F x r).toReal :=
    ENNReal.toReal_pos (lx (n+1)).ne' (measure_ne_top _ _)
  have pw : 0 < (K.whole F x r).toReal :=
    ENNReal.toReal_pos ((lx (n+1)).trans_le (K.contained a r F x)).ne' (measure_ne_top _ _)
  have pm : 0 < (K.whole F (shift 1 x) u).toReal := by
    rw [e,ENNReal.toReal_mul] at pp
    exact pos_of_mul_pos_right pp px.le
  have pf : 0 < (K.fraction a F x r).toReal := by
    rw [Conditional.fraction,ENNReal.toReal_div]
    exact div_pos pp pw
  have l := Report.bits_mul pf pw
  rw [Conditional.fraction,ENNReal.toReal_div,div_mul_cancel₀ _ pw.ne',e,ENNReal.toReal_mul,
    Report.bits_mul px pm] at l
  unfold fee fluctuation Conditional.localInfo Conditional.surprise
  rw [Conditional.fraction,ENNReal.toReal_div]
  change bits (K.whole F x r).toReal = bits (K.whole F (shift 1 x) u).toReal +
    bits (K.probability a x).toReal - _ - (bits ((K.part a F x r).toReal /
    (K.whole F x r).toReal) - _)
  rw [e,ENNReal.toReal_mul]
  linarith only [l]

end MetricFactor

end CutOverlaps.History.Junction
end
