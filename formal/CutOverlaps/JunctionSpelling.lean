import CutOverlaps.JunctionReturns

/-! The return words on each side are read without the opposite
half. The forward reader uses the future version of the state. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip
variable [Countable A]

variable {x y : Path A} {S T : Set (Path A)}

omit [Countable A] [MeasurableSpace A] in
theorem past_shift (e : past x = past y) (k : ℤ) (hk : k ≤ 0) :
    past (shift k x) = past (shift k y) := by
  funext i
  exact same_before e (by omega)

omit [Countable A] in
theorem delay_eq (p : Law A) (s : ℕ) (e : past x = past y) :
    delay (p.cell s) x = delay (p.cell s) y := by
  unfold delay age
  apply congrArg (· + 1 : ℕ → ℕ)
  apply congrArg seek
  funext k
  change (p.left (past _) = s) = (p.left (past _) = s)
  rw [add_at,add_at,past_shift e _ (by omega)]

omit [Countable A] in
theorem prev_eq (p : Law A) (s : ℕ) (e : past x = past y) :
    past (prev (p.cell s) x) = past (prev (p.cell s) y) := by
  unfold prev
  rw [delay_eq p s e]
  exact past_shift e _ (by omega)

omit [Countable A] in
theorem into_eq (p : Law A) (s : ℕ) (e : past x = past y) :
    into p s x = into p s y := by
  unfold into prev
  rw [delay_eq p s e]
  apply congrArg List.ofFn
  funext i
  exact same_before e (by omega)

theorem before_eq (hs : s ∈ p.active) (e : past x = past y) :
    before hs x = before hs y := by
  funext i
  apply congrArg (label hs)
  apply into_eq
  induction i with
  | zero => exact e
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact prev_eq p s ih

omit [Countable A] [MeasurableSpace A] in
theorem future_shift (e : future x = future y) (k : ℕ) :
    future (shift k x) = future (shift k y) := by
  funext i
  simpa only [future_at,shift,Nat.cast_add] using congrFun e (i+k)

def matchesAt (S T : Set (Path A)) (x y : Path A) :=
  ∀ k : ℕ, shift k x ∈ S ↔ shift k y ∈ T

omit [Countable A] [MeasurableSpace A] in
theorem matching_gap (e : matchesAt S T x y) : gap S x = gap T y := by
  unfold gap wait
  apply congrArg (· + 1 : ℕ → ℕ)
  apply congrArg seek
  funext k
  apply propext
  simpa only [add_at,Nat.cast_succ,add_comm] using e (k+1)

omit [Countable A] [MeasurableSpace A] in
theorem matching_next (e : matchesAt S T x y) :
    matchesAt S T (next S x) (next T y) := by
  intro k
  rw [next_eq,next_eq,matching_gap e,add_at,add_at,←Nat.cast_add]
  exact e _

omit [Countable A] [MeasurableSpace A] in
theorem matching_iterates (e : matchesAt S T x y) (h : future x = future y) (i : ℕ) :
    matchesAt S T ((next S)^[i] x) ((next T)^[i] y) ∧
      future ((next S)^[i] x) = future ((next T)^[i] y) := by
  induction i with
  | zero => exact ⟨e,h⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    refine ⟨matching_next ih.1,?_⟩
    rw [next_eq,next_eq,matching_gap ih.1]
    exact future_shift ih.2 _

theorem after_eq (hs : s ∈ p.active) (e : matchesAt S T x y) (h : future x = future y) :
    after hs S x = after hs T y := by
  funext i
  obtain ⟨a,b⟩ := matching_iterates e h i
  unfold after
  dsimp only
  rw [matching_gap a]
  apply congrArg (label hs)
  apply congrArg List.ofFn
  funext j
  simpa only [future_at] using congrFun b j.val

def futureCell (p : Law A) (s : ℕ) := {x : Path A | p.right (future x) = s}

omit [Countable A] in
theorem futureCell_m (p : Law A) (s : ℕ) : MeasurableSet (futureCell p s) :=
  (p.right_m.comp future_m) (measurableSet_singleton s)

theorem read_right (hs : s ∈ p.active) :
    ∀ᵐ x ∂p.atState s, ∀ y, future x = future y →
      after hs (p.cell s) x = after hs (futureCell p s) y := by
  apply (p.at_iff s).mpr
  have all := ae_all_iff.mpr (fun n : ℕ => (p.moves n).quasiMeasurePreserving.ae p.agree)
  filter_upwards [all] with x hx
  intro _ y e
  refine after_eq hs (fun k => ?_) e
  change p.state (shift k x) = s ↔ p.right (future (shift k y)) = s
  rw [hx k,future_shift e]

end Trip

end CutOverlaps.History.Junction
end

/-! A representative records the values of the exact quotient map on
the actual source carrier. A substitute need not be an admissible word. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

structure Scheme (p : Law A) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] where
  Y : Path A → E
  f : A → E ≃ᵃ[ℝ] E
  V : ℕ → Submodule ℝ E
  atlas : Atlas p Y f
  compat : Compatible p Y f V

namespace Scheme

variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

def emit (i j : ℕ) (w : List A) : {z : E // z ∈ p.room d.Y j} → E ⧸ d.V i :=
  fun z => Submodule.Quotient.mk (points d.f w z.val)

def Same (i j : ℕ) (u v : List A) : Prop := d.emit i j u = d.emit i j v

theorem same_iff : d.Same i j u v ↔
    ∀ z ∈ p.room d.Y j, points d.f u z - points d.f v z ∈ d.V i := by
  exact ⟨fun h z hz => (Submodule.Quotient.eq _).mp (congrFun h ⟨z,hz⟩),
    fun h => funext fun z => (Submodule.Quotient.eq _).mpr (h _ z.property)⟩

theorem same_refl (i j : ℕ) (u : List A) : d.Same i j u u := rfl

theorem same_trans (h : d.Same i j u v) (l : d.Same i j v w) : d.Same i j u w :=
  Eq.trans h l

theorem same_symm (h : d.Same i j u v) : d.Same i j v u := Eq.symm h

theorem transport (u : List A) {x y : E} {U : Submodule ℝ E} (h : x - y ∈ U) :
    points d.f u x - points d.f u y ∈ planes d.f u U := by
  induction u with
  | nil => exact h
  | cons a u ih =>
    refine Submodule.mem_map.mpr ⟨_,ih,?_⟩
    exact (d.f a).toAffineMap.linearMap_vsub (points d.f u x) (points d.f u y)

theorem app (u v : List A) (x : E) : points d.f (u ++ v) x = points d.f u (points d.f v x) :=
  move_append _ _ _ _

variable [Countable A]

theorem image (h : p.route (p.cell i) (p.cell j) u) {z : E} :
    points d.f u z ∈ p.room d.Y i ↔ z ∈ p.room d.Y j := by
  rw [← show flats d.f u (p.room d.Y j) = p.room d.Y i from
    Along.product d.atlas h]
  exact acts _ _

theorem same_append (hu : p.route (p.cell i) (p.cell j) u)
    (hv : p.route (p.cell j) (p.cell k) v) (ea : d.Same i j u a) (eb : d.Same j k v b) :
    d.Same i k (u ++ v) (a ++ b) := by
  apply d.same_iff.mpr
  intro z hz
  have inner := d.same_iff.mp eb z hz
  have member : points d.f b z ∈ p.room d.Y j :=
    (AffineSubspace.vsub_left_mem_direction_iff_mem ((d.image hv).mpr hz) _).mp
      (d.compat.inside j (p.route_left hv) inner)
  have outer := d.transport u inner
  rw [show planes d.f u (d.V j) = d.V i from d.compat.along.product hu] at outer
  rw [d.app,d.app]
  simpa only [sub_add_sub_cancel] using (d.V i).add_mem outer (d.same_iff.mp ea _ member)

theorem same_extend (hu : p.route (p.cell j) (p.cell k) u) (e : d.Same i j v w) :
    d.Same i k (v ++ u) (w ++ u) := by
  apply d.same_iff.mpr
  intro z hz
  rw [d.app,d.app]
  exact d.same_iff.mp e _ ((d.image hu).mpr hz)

theorem same_cancel (hu : p.route (p.cell j) (p.cell k) u)
    (e : d.Same i k (v ++ u) (w ++ u)) : d.Same i j v w := by
  apply d.same_iff.mpr
  intro z hz
  have hit : (points d.f u).symm z ∈ p.room d.Y k :=
    (d.image hu).mp (by rwa [Equiv.apply_symm_apply])
  have a := d.same_iff.mp e _ hit
  rwa [d.app,d.app,Equiv.apply_symm_apply] at a

end Scheme

end CutOverlaps.History.Junction
end

/-! A positive common state gives a countable stationary ergodic
word process satisfying reverse domination and trivial common field.
Its one-letter costs are computed in original time. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip
variable [Countable A]

open scoped ENNReal
variable [MeasurableSingletonClass A]

theorem split_law (hs : s ∈ p.active) :
    let w := (process hs).map (CommonStates.Process.cut 0)
    w ≪ w.fst.prod w.snd ∧ CommonStates.Readout.Trivial w := by
  let l := fun z : Stream A => before hs (sew (z,z))
  let r := fun z : Stream A => after hs (futureCell p s) (sew (z,z))
  have ml : Measurable l :=
    (before_m hs).comp (sew_m.comp (measurable_id.prodMk measurable_id))
  have mr : Measurable r :=
    (after_m hs (futureCell_m p s)).comp (sew_m.comp (measurable_id.prodMk measurable_id))
  have e : (process hs).map (CommonStates.Process.cut 0) =
      (p.atState s).map (fun x => (l (past x),r (future x))) := by
    rw [process,Measure.map_map (CommonStates.Process.m_cut _) (blocks_m hs)]
    apply Measure.map_congr
    filter_upwards [read_right hs] with x hx
    have h : past x = past (sew (past x,past x)) :=
      (congrArg Prod.fst (cut_sew (past x,past x))).symm
    have k : future x = future (sew (future x,future x)) :=
      (congrArg Prod.snd (cut_sew (future x,future x))).symm
    exact Prod.ext ((left hs x).trans (before_eq hs h)) ((right hs x).trans (hx _ k))
  dsimp only
  rw [e]
  exact (p.two_sides hs ml mr).2

def induced (hs : s ∈ p.active) : Law (Trip p s) where
  μ := process hs
  erg := stationary hs
  ac := ac_of_pair (split_law hs).1

theorem trivial (hs : s ∈ p.active) : CommonStates.Readout.Trivial (induced hs).pair :=
  (split_law hs).2

theorem full (hs : s ∈ p.active) (i : Trip p s) :
    (induced hs).μ {u | u 0 = i} ≠ 0 := every_letter hs i

omit [MeasurableSingletonClass A] in
theorem first_word (hs : s ∈ p.active) :
    ∀ᵐ x ∂p.atState s, (blocks hs x 0).word = chunk (gap (p.cell s) x) x := by
  filter_upwards [forward_word hs] with x h
  rw [zeroth]
  exact h

def charge (g : A → ℝ≥0∞) (w : List A) := (w.map g).sum

omit [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem charge_chunk (g : A → ℝ≥0∞) (x : Path A) (n : ℕ) :
    charge g (chunk n x) = ∑ i ∈ Finset.range n, g (shift i x 0) := by
  induction n with
  | zero => simp [charge,chunk]
  | succ n ih =>
    rw [chunk_add,chunk_one,Finset.sum_range_succ,←ih]
    simp [charge]

theorem charge_integral (hs : s ∈ p.active) (g : A → ℝ≥0∞) :
    (∫⁻ u, charge g (u 0).word ∂(induced hs).μ) =
      (p.μ (p.cell s))⁻¹ * ∫⁻ x, g (x 0) ∂p.μ := by
  have m : Measurable (fun u : Path (Trip p s) => charge g (u 0).word) :=
    (measurable_of_countable (fun i : Trip p s => charge g i.word)).comp (measurable_pi_apply _)
  have mg : Measurable (fun x : Path A => g (x 0)) :=
    (measurable_of_countable g).comp (measurable_pi_apply _)
  change (∫⁻ u, charge g (u 0).word ∂(p.atState s).map (blocks hs)) = _
  rw [lintegral_map m (blocks_m hs),←kac_cond hs mg]
  apply lintegral_congr_ae
  filter_upwards [first_word hs] with x hx
  rw [hx,charge_chunk]
  rfl

theorem mean_length (hs : s ∈ p.active) :
    (∫⁻ u, ((u 0).word.length : ℝ≥0∞) ∂(induced hs).μ) = (p.μ (p.cell s))⁻¹ := by
  have m : Measurable (fun u : Path (Trip p s) => ((u 0).word.length : ℝ≥0∞)) :=
    (measurable_of_countable (fun i : Trip p s => (i.word.length : ℝ≥0∞))).comp
      (measurable_pi_apply _)
  change (∫⁻ u, ((u 0).word.length : ℝ≥0∞) ∂(p.atState s).map (blocks hs)) = _
  rw [lintegral_map m (blocks_m hs),←kac_length hs]
  apply lintegral_congr_ae
  filter_upwards [first_word hs] with x hx
  rw [hx,length_chunk]

end Trip

end CutOverlaps.History.Junction
end

/-! A raw representative in the equivalence class of a product on
the true quotient. Conditioning on both endpoints makes this exactly
the report of the induced map. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

def choose {I : Type*} (read : I → List A) (i j : ℕ) (u : I) :=
  (Quotient.mk (Setoid.ker (d.emit i j ∘ read)) u).out

theorem choose_same {I : Type*} (read : I → List A) (i j : ℕ) (u : I) :
    d.Same i j (read u) (read (d.choose read i j u)) :=
  Eq.symm (Quotient.mk_out (s := Setoid.ker (d.emit i j ∘ read)) u)

theorem choose_eq {I : Type*} (read : I → List A) (i j : ℕ) (u v : I) :
    d.choose read i j u = d.choose read i j v ↔ d.Same i j (read u) (read v) := by
  constructor
  · intro h
    have a := d.choose_same read i j u
    rw [h] at a
    exact d.same_trans a (d.same_symm (d.choose_same read i j v))
  intro h
  exact congrArg Quotient.out (Quotient.sound (s := Setoid.ker (d.emit i j ∘ read)) h)

omit [MeasurableSpace A] in
theorem letters (n : ℕ) (x : Path A) : List.ofFn (block 0 n x) = chunk n x := by
  apply congrArg List.ofFn
  funext i
  simp [block]

def ends (p : Law A) (n : ℕ) : Report (Path A) (ℕ × ℕ) :=
  (Report.point p.state_m).pair ((Report.point p.state_m).pull (measurable_shift n))

theorem ends_val (p : Law A) (n : ℕ) (x : Path A) :
    ends p n x = (p.state x,p.state (shift n x)) := rfl

variable [Countable A] [MeasurableSingletonClass A]

def raw (A : Type*) [MeasurableSpace A] [MeasurableSingletonClass A] (n : ℕ) :
    Report (Path A) (Word A n) := Report.point (measurable_block 0 n)

def representative (n : ℕ) : Report (Path A) (Word A n) :=
  ((ends p n).pair (raw A n)).post (fun z => d.choose List.ofFn z.1.1 z.1.2 z.2)

theorem represents (n : ℕ) (x : Path A) :
    d.Same (p.state x) (p.state (shift n x)) (chunk n x)
      (List.ofFn (d.representative n x)) := by
  rw [←letters]
  exact d.choose_same List.ofFn _ _ _

theorem representative_eq (n : ℕ) {x y : Path A} (e : ends p n x = ends p n y) :
    d.representative n x = d.representative n y ↔
      d.Same (p.state x) (p.state (shift n x)) (chunk n x) (chunk n y) := by
  change d.choose List.ofFn (ends p n x).1 (ends p n x).2 (block 0 n x) =
    d.choose List.ofFn (ends p n y).1 (ends p n y).2 (block 0 n y) ↔ _
  rw [←e,d.choose_eq,letters,letters]
  rfl

def spelling (n : ℕ) (X : Report (Path A) (Word A n)) :=
  ∀ᵐ x ∂p.μ, d.Same (p.state x) (p.state (shift n x)) (chunk n x) (List.ofFn (X x))

theorem canonical (n : ℕ) : d.spelling n (d.representative n) :=
  Eventually.of_forall (d.represents n)

omit [Countable A] in
theorem literal (n : ℕ) : d.spelling n (raw A n) := by
  apply Eventually.of_forall
  intro x
  change d.Same _ _ _ (List.ofFn (block 0 n x))
  rw [letters]
  rfl

theorem substitute {n : ℕ} {X : Report (Path A) (Word A n)} (h : d.spelling n X)
    {ν : Measure (Path A)} (ac : ν ≪ p.μ) [IsProbabilityMeasure ν]
    [Finite A] [Nonempty A] :
    Report.given ν (d.representative n) (ends p n) ≤ Report.H ν X := by
  letI := Fintype.ofFinite A
  apply Report.conditional_finer (Report.uniform _ _).1 (Report.uniform _ _).1
  have hh := ac.ae_le h
  filter_upwards [hh] with x hx
  filter_upwards [hh] with y hy
  intro e f
  apply (d.representative_eq n e).mpr
  rw [ends_val,ends_val,Prod.mk.injEq] at e
  rw [←e.1,←e.2] at hx
  rw [f] at hy
  exact d.same_trans hy (d.same_symm hx)

end Scheme

end CutOverlaps.History.Junction
end

/-! The return clock, its first moment and its convergence in mean. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

def clock (p : Law A) (s k : ℕ) (x : Path A) :=
  ∑ i ∈ Finset.range k, gap (p.cell s) ((next (p.cell s))^[i] x)

theorem step (p : Law A) (s k : ℕ) (x : Path A) :
    clock p s (k+1) x = clock p s k x + gap (p.cell s) ((next (p.cell s))^[k] x) :=
  Finset.sum_range_succ _ _

theorem reading (p : Law A) (s k : ℕ) (x : Path A) :
    (next (p.cell s))^[k] x = shift (clock p s k x) x := by
  induction k with
  | zero => simp [clock]
  | succ k ih =>
    rw [Function.iterate_succ_apply',next_eq,step,ih,add_at,Nat.cast_add]

theorem clock_m (p : Law A) (s k : ℕ) : Measurable (clock p s k) :=
  Finset.measurable_sum _ (fun i _ =>
    (gap_m (p.cell_m s)).comp ((next_m (p.cell_m s)).iterate i))

theorem back (hs : s ∈ p.active) (k : ℕ) :
    ∀ᵐ x ∂p.atState s, p.state (shift (clock p s k x) x) = s := by
  have at_s : ∀ᵐ x ∂p.atState s, p.state x = s :=
    (p.at_iff s).mpr (Eventually.of_forall fun _ h => h)
  filter_upwards [((ergodic hs).toMeasurePreserving.iterate k).quasiMeasurePreserving.ae at_s]
    with x hx
  rwa [←reading]

def waiting (p : Law A) (s : ℕ) (x : Path A) := (gap (p.cell s) x : ℝ)

theorem waiting_m (p : Law A) (s : ℕ) : Measurable (waiting p s) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (gap_m (p.cell_m s))

theorem expected (hs : s ∈ p.active) :
    Integrable (waiting p s) (p.atState s) ∧
    (∫ x, waiting p s x ∂p.atState s) = (p.μ.real (p.cell s))⁻¹ := by
  have m := (waiting_m p s).aestronglyMeasurable (μ := p.atState s)
  have nn : 0 ≤ᶠ[ae (p.atState s)] waiting p s := Eventually.of_forall fun _ => Nat.cast_nonneg _
  have e : (∫⁻ x, ENNReal.ofReal (waiting p s x) ∂p.atState s) = (p.μ (p.cell s))⁻¹ := by
    simp only [waiting,ENNReal.ofReal_natCast,kac_length hs]
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal nn).mpr ?_⟩,?_⟩
  · rw [e]
    exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hs)
  rw [integral_eq_lintegral_of_nonneg_ae nn m,e,ENNReal.toReal_inv]
  rfl

theorem count_eq (p : Law A) (s k : ℕ) :
    (fun x => (clock p s k x:ℝ)) = Drift.total (next (p.cell s)) (waiting p s) k := by
  funext x
  unfold clock
  rw [Nat.cast_sum]
  rfl

theorem count_int (hs : s ∈ p.active) (k : ℕ) :
    Integrable (fun x => (clock p s k x:ℝ)) (p.atState s) := by
  haveI := p.at_prob hs
  rw [count_eq]
  exact Drift.total_integrable (ergodic hs).toMeasurePreserving (expected hs).1 _

theorem count_lim (hs : s ∈ p.active) :
    Tendsto (fun k : ℕ => ∫ x, |(clock p s k x:ℝ) / k - (p.μ.real (p.cell s))⁻¹| ∂p.atState s)
      atTop (𝓝 0) := by
  haveI := p.at_prob hs
  have h := Average.mean (ergodic hs) (waiting_m p s) (expected hs).1
    (fun _ => Nat.cast_nonneg _)
  simpa only [Average.avg,←count_eq,(expected hs).2] using h

end Trip

end CutOverlaps.History.Junction
end

/-! An arbitrary concatenation of local representatives preserves
the total product on the endpoint quotient. In particular no state
label at an internal boundary needs to be transmitted. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable {n m : ℕ}

omit [MeasurableSpace A] in
theorem append_letters (x : Word A n) (y : Word A m) :
    List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
  rw [List.ofFn_add]
  have left (i : Fin n) : Fin.append x y (Fin.castLE (Nat.le_add_right _ _) i) = x i :=
    Fin.append_left x y i
  simp only [left,Fin.append_right]

variable [Countable A] {X : Report (Path A) (Word A n)} {Y : Report (Path A) (Word A m)}

def joinWords (X : Report (Path A) (Word A n)) (Y : Report (Path A) (Word A m)) :
    Report (Path A) (Word A (n+m)) :=
  (X.pair (Y.pull (measurable_shift n))).post (fun z => Fin.append z.1 z.2)

theorem join (x : d.spelling n X) (y : d.spelling m Y) :
    d.spelling (n+m) (joinWords X Y) := by
  filter_upwards [p.segment n,(p.moves n).quasiMeasurePreserving.ae (p.segment m),
    x,(p.moves n).quasiMeasurePreserving.ae y] with a hn hm hx hy
  have b := d.same_append hn hm hx hy
  rw [add_at,←Nat.cast_add,←chunk_add] at b
  change d.Same _ _ _ (List.ofFn (Fin.append (X a) (Y (shift n a))))
  rwa [append_letters]

def priced (ν : Measure (Path A)) (k n : ℕ) (r : ℝ) : Prop :=
  ∃ X : Report (Path A) (Word A n), d.spelling n X ∧
    Report.H ν (X.pull (measurable_shift k)) ≤ r

variable {ν : Measure (Path A)} {l : ℕ} {r t : ℝ}

omit [Countable A] in
theorem higher (h : d.priced ν l n r) (le : r ≤ t) : d.priced ν l n t := by
  obtain ⟨X,hX,b⟩ := h
  exact ⟨X,hX,b.trans le⟩

end Scheme
namespace Scheme

variable (d : Scheme p E) {m n l : ℕ} {r u : ℝ}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

def symbol (A : Type*) [Fintype A] := Real.log (Fintype.card A) / Real.log 2

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem symbol_nn (A : Type*) [Fintype A] [Nonempty A] : 0 ≤ symbol A :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))) log_two_pos.le

theorem raw_price (ν : Measure (Path A)) [IsProbabilityMeasure ν] (l n : ℕ) :
    d.priced ν l n (n * symbol A) := by
  refine ⟨raw A n,d.literal n,?_⟩
  have h := (Report.uniform ν ((raw A n).pull (measurable_shift l))).2
  simpa only [Word,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow,mul_div_assoc,
    symbol] using h

omit [MeasurableSingletonClass A] in
theorem concatenate (h : d.priced ν l n r) (h' : d.priced ν (l+n) m u) :
    d.priced ν l (n+m) (r+u) := by
  obtain ⟨X,hX,bX⟩ := h
  obtain ⟨Y,hY,bY⟩ := h'
  obtain ⟨i,b⟩ := Report.combined
    (Report.uniform ν (X.pull (measurable_shift l))).1
    (Report.uniform ν (Y.pull (measurable_shift (l+n:ℕ)))).1
  refine ⟨joinWords X Y,d.join hX hY,(Report.finer i ?_).2.trans
    (b.trans (add_le_add bX bY))⟩
  refine Eventually.of_forall fun x => Eventually.of_forall fun y h => ?_
  change (X (shift l y), Y (shift (l+n:ℕ) y)) = (X (shift l x), Y (shift (l+n:ℕ) x)) at h
  change Fin.append (X (shift l y)) (Y (shift n (shift l y))) =
    Fin.append (X (shift l x)) (Y (shift n (shift l x)))
  rw [add_at,add_at,←Nat.cast_add]
  exact congrArg (fun z : Word A n × Word A m => Fin.append z.1 z.2) h

def charge (ν : Measure (Path A)) (n : ℕ) :=
  Report.given ν (d.representative n) (ends p n)

def free (ν : Measure (Path A)) (n : ℕ) := Report.H ν (d.representative n)

theorem infer_price (ac : ν ≪ p.μ) (h : d.priced ν 0 n r) : d.charge ν n ≤ r := by
  obtain ⟨X,hX,b⟩ := h
  have eq : X.pull (measurable_shift (0:ℕ)) = X := by
    cases X
    simp [Report.pull]
  rw [eq] at b
  exact (d.substitute hX ac).trans b

end Scheme

end CutOverlaps.History.Junction
end

/-! Compare the k-th return directly to floor(k / p_s), obtaining a
bound for the expected number of intervening raw letters. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

def scale (p : Law A) (s : ℕ) := (p.μ.real (p.cell s))⁻¹
def target (p : Law A) (s k : ℕ) := ⌊k * scale p s⌋₊

theorem scale_pos (hs : s ∈ p.active) : 0 < scale p s :=
  inv_pos.mpr (ENNReal.toReal_pos hs (measure_ne_top _ _))

theorem unbounded (hs : s ∈ p.active) : Tendsto (target p s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (scale_pos hs))

theorem speed (hs : s ∈ p.active) :
    Tendsto (fun k : ℕ => (target p s k:ℝ) / k) atTop (𝓝 (scale p s)) := by
  have l := (tendsto_nat_floor_div_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const (scale_pos hs))).mul_const (scale p s)
  rw [one_mul] at l
  apply l.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  change (target p s k:ℝ) / (k * scale p s) * scale p s = _
  rw [←div_div,div_mul_cancel₀ _ (scale_pos hs).ne']

def error (p : Law A) (s k n : ℕ) (x : Path A) := |(clock p s k x:ℝ) - n|

theorem int_error (hs : s ∈ p.active) (k n : ℕ) :
    Integrable (error p s k n) (p.atState s) := by
  haveI := p.at_prob hs
  exact ((count_int hs k).sub (integrable_const _)).abs

theorem negligible (hs : s ∈ p.active) :
    Tendsto (fun k : ℕ => (∫ x, error p s k (target p s k) x ∂p.atState s) / k)
      atTop (𝓝 0) := by
  haveI := p.at_prob hs
  have lim := (count_lim hs).add (((speed hs).const_sub (scale p s)).abs)
  rw [sub_self,abs_zero,zero_add] at lim
  refine squeeze_zero (fun k => div_nonneg (integral_nonneg fun _ => abs_nonneg _)
    (Nat.cast_nonneg _)) (fun k => ?_) lim
  let x := fun y => (clock p s k y:ℝ) / k
  let c := scale p s
  let t := (target p s k:ℝ) / k
  have ix : Integrable x (p.atState s) := (count_int hs k).div_const _
  have ic : Integrable (fun y => |x y - c|) (p.atState s) := (ix.sub (integrable_const _)).abs
  have it : Integrable (fun y => |x y - t|) (p.atState s) := (ix.sub (integrable_const _)).abs
  have le := integral_mono it (show Integrable (fun y => |x y - c| + |c-t|) (p.atState s)
    from ic.add (integrable_const _)) (fun y => abs_sub_le (x y) c t)
  rw [integral_add ic (integrable_const _),integral_const,probReal_univ,one_smul] at le
  apply le_of_eq_of_le _ le
  simp only [x,t,←sub_div,abs_div,Nat.abs_cast,integral_div,error]

end Trip

end CutOverlaps.History.Junction
end

/-! Explicit concatenation recovers the original letters up to the
k-th return. No assumption is made about the independence of the words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

def serial (w : List (Trip p s)) := (w.map word).flatten

variable [Countable A]

theorem read_clock (hs : s ∈ p.active) (k : ℕ) :
    ∀ᵐ x ∂p.atState s, serial (chunk k (blocks hs x)) = chunk (clock p s k x) x := by
  induction k with
  | zero => simp [clock,serial,chunk]
  | succ k ih =>
    filter_upwards [ih,((ergodic hs).toMeasurePreserving.iterate k).quasiMeasurePreserving.ae
      (forward_word hs)] with x he hw
    rw [chunk_add,chunk_one,step,chunk_add]
    have e : shift k (blocks hs x) 0 = forward hs ((next (p.cell s))^[k] x) := by
      simpa [shift] using pos_at hs x k
    rw [e]
    rw [reading] at hw
    simp only [serial,List.map_append,List.map_cons,List.map_nil,List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil,hw,out,reading]
    rw [←he]
    rfl

variable [MeasurableSingletonClass A]

theorem preserve_blocks (hs : s ∈ p.active) :
    MeasurePreserving (blocks hs) (p.atState s) (induced hs).μ :=
  ⟨blocks_m hs,rfl⟩

end Trip

end CutOverlaps.History.Junction
end
