import CutOverlaps.ConformalDimension
import CutOverlaps.SecantPrice
import CutOverlaps.SignalSlopes
import CutOverlaps.SlopeDiameter

/-! A report at the realized scale makes every slightly coarser point reading inexpensive. -/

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

open Signal Angles

def locates (f : A → Lift E) (o : E) (C : ℝ) (n : ℕ) (R : Cells (Path A)) :=
  ∀ x y, y ∈ R.atPoint x → dist (point f o x) (point f o y) ≤ C * localScale f o n x

omit [Nontrivial E] [Nonempty A] [MeasurableSpace E] [BorelSpace E] in
include q ho in
theorem typical_scale {a B : ℝ} (ha : 0 ≤ a) (lt : a < exponent f o p) (pos : 0 < B)
    (η : ℝ) (live : 0 < η) :
    ∃ U : Set (Path A), MeasurableSet U ∧ p.law.real Uᶜ ≤ η ∧
      ∀ᶠ n : ℕ in atTop, ∀ x ∈ U, B * localScale f o n x ≤ period (linearLevel a n) := by
  obtain ⟨b,mid,below⟩ := exists_between lt
  obtain ⟨ms,M,hM⟩ := q.speed_bounds ho
  have high (x) := (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (hM x))
  obtain ⟨U,m,price,k,all⟩ := Drift.uniform_lower (p.ergodic (b := 1) one_ne_zero) ms
    (q.speed_integrable ho p) high below live
  refine ⟨U,m,price,?_⟩
  filter_upwards [Signal.line mid (1+bits (1/(2*B))+k)] with n hn
  intro x hx
  refine le_trans (Presentation.derivative_test pos (Lift.scale_pos _ _) ?_)
    (half_le_self (period_pos _).le)
  have rate := all x hx n
  rw [Drift.path_total] at rate
  change (linearLevel a n : ℝ) + bits (1/(2*B)) ≤ bits (localScale f o n x)
  rw [localScale,q.exact_sum ho]
  linarith only [hn,rate,Signal.upper ha n]

omit [Nontrivial E] in
theorem window_cost {a C : ℝ} (ha : 0 ≤ a) (lt : a < exponent f o p) (pos : 0 < C)
    (N : ℕ) (T : Finset (UnitVector E)) (R : ℕ → Cells (Path A))
    (close : ∀ n, locates f o C n (R n)) :
    Tendsto (fun n : ℕ => Cells.entropy p.law univ
      ((q.readings ho N T).cell 0 (linearLevel a n)) (R n) / n) atTop (𝓝 0) := by
  have z := (q.readings ho N T).sublinear p (P := R) (i := fun _ => 0) ha
  simp only [Coding.moved_zero] at z
  apply z
  intro η hη
  obtain ⟨U,m,price,all⟩ := q.typical_scale ho p ha lt (mul_pos q.c.constant_pos pos) η hη
  refine ⟨U,m,price,?_⟩
  filter_upwards [all] with n good
  intro x hx y hy i
  simp only [Nat.cast_zero,shift_zero]
  refine (q.grid_coordinate ho N T x y i).trans ?_
  have h := mul_le_mul_of_nonneg_left (close n x y hy) q.c.constant_pos.le
  rw [←mul_assoc] at h
  exact h.trans (good x hx)

end Core
end CutOverlaps.Lorentz
end

/-! The residual information is uniformly sublinear over all reports of the prescribed accuracy. -/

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

open Signal

omit [Nontrivial E] in
include late fine in
theorem grid_remainder (n L : ℕ) (R : Cells (Path A)) :
    (q.source ho).remainder p n R ≤
      (q.source ho).pointInfo p n - entropyOf p ((q.readings ho N T).cell 0 L) +
        Cells.entropy p.law univ ((q.readings ho N T).cell 0 L) R := by
  let K := range (point f o)
  letI := q.compact_model (K := K) rfl ho N
  let s := view ho (K := K) rfl late (q.range_forward ho) fine
  let ms := view_m ho (K := K) rfl late (q.range_forward ho) fine
  obtain ⟨V,e⟩ := s.grid_reading ms 0 L
  have u := (s.observed ms).remainder_grid p n R V
  rw [e] at u
  unfold s ms at u
  rw [Observation.remainder,Observation.pointInfo,same_alone,same_alone] at u
  exact u

theorem small_remainder {C ε : ℝ} (pos : 0 < C) (live : 0 < ε)
    (R : ℕ → Cells (Path A)) (close : ∀ n, locates f o C n (R n)) :
    ∀ᶠ n : ℕ in atTop, (q.source ho).remainder p n (R n) ≤ ε*n := by
  obtain ⟨N,late⟩ := q.late
  obtain ⟨T,fine⟩ := directions E
  let s := (q.source ho).projection p
  have nn : 0 ≤ s := by
    apply ge_of_tendsto' (q.information_limit ho p)
    exact fun n => div_nonneg (sub_nonneg.mpr ((q.source ho).alone_le p _)) (Nat.cast_nonneg _)
  obtain ⟨c,lc,sc⟩ := exists_between (sub_lt_self s live)
  obtain ⟨a,ha,below,ratio⟩ := grid_slope (q.positive ho p) nn sc
  have lower := ((q.grid_estimates ho late fine p).2.comp
    (Signal.diverge ha)).eventually_const_lt ratio
  have left := (q.information_limit ho p).sub (tendsto_const_nhds (x := c))
  have cost := q.window_cost ho p ha.le below pos N T R close
  have u : s - c + 0 < ε := by linarith only [lc]
  filter_upwards [(left.add cost).eventually_lt_const u,lower,eventually_gt_atTop 0]
    with n le grid pn
  let L := linearLevel a n
  let X := (q.readings ho N T).cell 0 L
  have hn := Nat.cast_pos (α := ℝ) |>.mpr pn
  have low := Signal.lower a n
  have hl : 0 < (L:ℝ) := (mul_pos ha hn).trans_le low
  have bound : c*n ≤ entropyOf p X := by
    by_cases pc : 0 ≤ c
    · calc
        c*n = (c/a)*(a*n) := by field_simp
        _ ≤ (c/a)*L := mul_le_mul_of_nonneg_left low (div_nonneg pc ha.le)
        _ ≤ _ := ((lt_div_iff₀ hl).mp grid).le
    exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp pc).le hn.le).trans
      (Cells.entropy_nonneg p.law MeasurableSet.univ _ _)
  apply (q.grid_remainder ho late fine p n L (R n)).trans
  apply (div_le_iff₀ hn).mp
  rw [add_div,sub_div]
  apply le_trans _ le.le
  exact add_le_add (sub_le_sub_left ((le_div_iff₀ hn).mpr bound) _) le_rfl

end Core
end CutOverlaps.Lorentz
end

/-! Uniform charge for all reports and all continuations of at most linear length. -/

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

open Cells

def radiusFactor (q : Core Ω f) := q.c.distortion * Metric.diam q.I

omit [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace E] [BorelSpace E] [Nonempty A] [Nontrivial E] in
theorem radiusFactor_nn (q : Core Ω f) : 0 ≤ q.radiusFactor :=
  mul_nonneg q.c.distortion_pos.le Metric.diam_nonneg

omit [MeasurableSpace E] [BorelSpace E] [Nonempty A] [Nontrivial E] in
include ho in
theorem word_locates (n : ℕ) : locates f o q.radiusFactor n (words A n) := by
  intro x y same
  refine (q.two_point ho n x y same).2.trans ?_
  have b := Metric.dist_le_diam_of_mem q.compact.isBounded
    (q.member ho (shift n x)) (q.member ho (shift n y))
  rw [radiusFactor,mul_right_comm _ (Metric.diam q.I)]
  exact mul_le_mul_of_nonneg_left b (mul_pos q.c.distortion_pos (Lift.scale_pos _ _)).le

theorem uniform_remainder (C : ℝ) {ε : ℝ} (live : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ R : Cells (Path A), locates f o C n R →
      (q.source ho).remainder p n R ≤ ε*n := by
  let B := max C (q.radiusFactor + 1)
  have pb : 0 < B := lt_max_of_lt_right (by linarith [q.radiusFactor_nn])
  let bad (n : ℕ) (R : Cells (Path A)) :=
    locates f o C n R ∧ ε*n < (q.source ho).remainder p n R
  let R (n : ℕ) := if h : ∃ Q, bad n Q then h.choose else words A n
  have near (n : ℕ) : locates f o B n (R n) := by
    intro x y same
    unfold R at *
    split at same
    next h =>
      exact (h.choose_spec.1 x y same).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Lift.scale_pos _ _).le)
    exact (q.word_locates ho n x y same).trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right one_pos.le).trans (le_max_right _ _))
        (Lift.scale_pos _ _).le)
  filter_upwards [q.small_remainder ho p pb live R near] with n all
  intro Q hQ
  by_contra! contra
  have h : ∃ Q, bad n Q := ⟨Q,hQ,contra⟩
  rw [show R n = h.choose from dif_pos h] at all
  exact (not_lt.mpr all) h.choose_spec.2

theorem uniform_charge {B : ℝ} (Bpos : 0 ≤ B) (C : ℝ) {ε : ℝ} (live : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (m : ℝ) ≤ B*n →
      ∀ R : Cells (Path A), (words A n).refines R →
      locates f o C (n+m) (R.pair (Grid.moved (words A m) n)) →
      ∀ V : Cells E,
        cmi p.law (words A n) ((Grid.moved (words A m) n).pair ((q.source ho).read V)) R ≤ ε*n := by
  let δ := ε/(2+B)
  have pd : 0 < δ := by unfold δ; positivity
  have e : δ*(2+B) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp (q.uniform_remainder ho p C pd)
  filter_upwards [eventually_ge_atTop M,(out p).eventually_lt_const pd,
    eventually_gt_atTop 0] with n big low pos
  intro m le R seen near V
  refine ((q.source ho).joint_price p seen m V).trans ?_
  have u := hM (n+m) (by omega) _ near
  rw [Nat.cast_add] at u
  rw [←e]
  linarith only [u,mul_le_mul_of_nonneg_left le pd.le,
    (div_lt_iff₀ (Nat.cast_pos.mpr pos)).mp low]

end Core
end CutOverlaps.Lorentz
end

/-! A prefix report to exponential precision pays for a linearly long continuation and arbitrary finite observations of the endpoint. -/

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

open Cells

def accurate (f : A → Lift E) (o : E) (n : ℕ) (R : Cells (Path A)) (r : ℝ) :=
  ∀ x y, y ∈ R.atPoint x → ∀ z ∈ range (point f o),
    dist (evaluate (multiply f n x).act z) (evaluate (multiply f n y).act z) ≤ r

omit [FiniteDimensional ℝ E] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [BorelSpace E] [Nonempty A] [Nontrivial E] in
theorem put_end (x y : Path A) (n m : ℕ)
    (h : block 0 m (shift n y) = block 0 m (shift n x)) :
    ∃ w, block 0 (n+m) w = block 0 (n+m) x ∧
      point f o (shift n w) = point f o (shift n y) := by
  let w : Path A := fun i => if i < n then x i else y i
  refine ⟨w,?_,future _ _ ?_⟩
  · funext i
    simp only [block,w,Nat.cast_zero,zero_add]
    split
    · rfl
    next le =>
      have e := congrFun h ⟨i.val - n,by omega⟩
      simp only [block,shift,Nat.cast_zero,zero_add] at e
      rwa [show ((i.val - n : ℕ) : ℤ) + n = i.val by omega] at e
  intro i hi
  simp [shift,w,not_lt.mpr (show (n : ℤ) ≤ i+n by omega)]

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [Nonempty A] in
include ho in
theorem joint_locates (n m : ℕ) {r : ℝ} {R : Cells (Path A)}
    (low : ∀ x, r ≤ localScale f o (n+m) x) (hR : accurate f o n R r) :
    locates f o (q.radiusFactor+1) (n+m) (R.pair (Grid.moved (words A m) n)) := by
  intro x y h
  obtain ⟨w,e,tail⟩ := put_end (f := f) (o := o) x y n m h.2
  have bound := q.word_locates ho (n+m) x w e
  have a := (Chunk.split (A := A) n m x (show w ∈ (words A (n+m)).atPoint x from e)).1
  have b := hR x y h.1 _ (mem_range_self (shift n y))
  rw [q.prefix_point ho n y,←tail,←multiply_depends f n a,q.prefix_point ho n w] at b
  rw [add_mul,one_mul]
  exact (dist_triangle _ _ _).trans (add_le_add bound (b.trans (low x)))

theorem continuation (B : ℕ) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ m ≤ B*n,
      ∀ R : Cells (Path A), (words A n).refines R → accurate f o n R (r^n) →
      ∀ V : Cells E,
        cmi p.law (words A n) ((Grid.moved (words A m) n).pair ((q.source ho).read V)) R ≤ ε*n := by
  obtain ⟨b,hb,small,low⟩ := q.lower
  refine ⟨b^(1+B),pow_pos hb _,pow_lt_one₀ hb.le small (by omega),?_⟩
  intro ε live
  filter_upwards [q.uniform_charge ho p (Nat.cast_nonneg B) (q.radiusFactor+1) live] with n hn
  intro m le R seen hR
  apply hn m (by exact_mod_cast le) R seen
  refine q.joint_locates ho n m (fun x => ?_) hR
  have t := low (List.ofFn (block 0 (n+m) x)) _ (q.member ho (shift (n+m) x))
  rw [List.length_ofFn,product_path] at t
  rw [←pow_mul,add_mul,one_mul]
  exact (pow_le_pow_of_le_one hb.le small.le (Nat.add_le_add_left le n)).trans t

end Core
end CutOverlaps.Lorentz
end

/-! Tag each spelling by the dyadic length of its actual product on the attractor. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz
open Components Phase
namespace Core
variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Ω K : Set E} {f : A → Lift E} {o : E} {N : ℕ}
variable [FiniteDimensional ℝ E] [Nontrivial E] [Fintype A] [Nonempty A]
    (q : Core Ω f) (ho : o ∈ Ω)

open Angles

def magnitudeAt (f : A → Lift E) (o : E) (n : ℕ) (x : Path A) :=
  size (range (point f o)) (multiply f n x).act

def level (f : A → Lift E) (o : E) (n : ℕ) (x : Path A) :=
  ⌊bits (magnitudeAt f o n x)⌋₊

omit [FiniteDimensional ℝ E] [Nontrivial E] [Fintype A] [Nonempty A] in
theorem level_depends (f : A → Lift E) (o : E) (n : ℕ) : Depends n (level f o n) := by
  intro x y e
  unfold level magnitudeAt
  rw [multiply_depends f n e]

include q ho

theorem magnitude_bounds (n : ℕ) (x : Path A) :
    localScale f o n x ≤ magnitudeAt f o n x ∧
    magnitudeAt f o n x ≤ q.c.distortion * localScale f o n x := by
  let w := List.ofFn (block 0 n x)
  have h := q.range_forward ho
  have c := q.compact_range ho
  have live := range_nonempty (point f o)
  have lo := Lift.le_size (product f w) (product_forward f h w) c
    (mem_range_self (shift n x))
  have hi := q.size_compare live c (q.range_inside ho) h w (q.member ho (shift n x))
  unfold w at *
  rw [product_path] at lo hi
  exact ⟨lo,hi⟩

theorem level_cap :
    ∃ b : ℕ, ∀ n : ℕ, ∀ x : Path A, level f o n x ≤ n*b := by
  obtain ⟨B,_,h⟩ := q.log_upper (range_nonempty (point f o)) (q.compact_range ho)
    (q.range_inside ho) (q.range_forward ho)
  obtain ⟨b,hb⟩ := exists_nat_gt B
  refine ⟨b,fun n x => ?_⟩
  have le := h (List.ofFn (block 0 n x))
  rw [List.length_ofFn,product_path] at le
  exact Nat.floor_le_of_le (by
    rw [Nat.cast_mul]
    exact le.trans (mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg n)))

theorem level_lower (n : ℕ) (x : Path A) :
    period (level f o n x) ≤ 2 * magnitudeAt f o n x := by
  have pos : 0 < magnitudeAt f o n x :=
    (Lift.scale_pos _ _).trans_le (q.magnitude_bounds ho n x).1
  have h := Nat.lt_floor_add_one (bits (magnitudeAt f o n x))
  rw [finer]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_contra! e
  have l := bits_mono pos e.le
  rw [period,bits_tolerance,Nat.cast_add,Nat.cast_one] at l
  exact h.not_ge l

theorem level_upper (n : ℕ) (x : Path A) :
    magnitudeAt f o n x ≤ max 1 q.c.constant * period (level f o n x) := by
  by_cases nn : 0 ≤ bits (magnitudeAt f o n x)
  · have e := Nat.floor_le nn
    refine le_trans ?_ (le_mul_of_one_le_left (period_pos _).le (le_max_left _ _))
    rw [bits] at e
    apply Real.log_le_log_iff ((Lift.scale_pos _ _).trans_le (q.magnitude_bounds ho n x).1)
      (period_pos _) |>.mp
    have l := (le_div_iff₀ log_two_pos).mp e
    rw [period,tolerance,Real.log_rpow (by norm_num : (0:ℝ) < 2),neg_mul]
    exact le_neg.mp l
  have upper := q.size_upper (range_nonempty (point f o)) (q.compact_range ho)
    (q.range_inside ho) (q.range_forward ho) (List.ofFn (block 0 n x))
  rw [List.length_ofFn,product_path] at upper
  have z : level f o n x = 0 := Nat.floor_of_nonpos (not_le.mp nn).le
  rw [z,period,tolerance_nat,pow_zero,mul_one]
  exact upper.trans ((mul_le_of_le_one_right q.c.constant_pos.le
    (pow_le_one₀ q.c.ratio_pos.le q.c.ratio_lt.le)).trans (le_max_right _ _))

end Core
end CutOverlaps.Lorentz
end

/-! Evaluate a word on a finite family of prescribed tails. All readings use the same level tag. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Core
open Components Phase Cells Angles
variable {A I J : Type*}

def insertTail (n : ℕ) (x v : Path A) := splice n (x,shift (-(n:ℤ)) v)

theorem insert_block (n : ℕ) (x v : Path A) :
    block 0 n (insertTail n x v) = block 0 n x := by
  funext i
  simp [block,insertTail,splice,i.isLt]

theorem insert_shift (n : ℕ) (x v : Path A) :
    ∀ i : ℤ, 0 ≤ i → shift n (insertTail n x v) i = v i := by
  intro i hi
  simp [insertTail,shift,splice,not_lt.mpr (show (n:ℤ) ≤ i+n by omega)]

theorem insert_depends (n : ℕ) (v : Path A) {x y : Path A} (e : block 0 n x = block 0 n y) :
    ∀ i : ℤ, 0 ≤ i → insertTail n x v i = insertTail n y v i := by
  intro i hi
  simp only [insertTail,splice]
  split
  next lt =>
    have h := congrFun e ⟨i.toNat,by omega⟩
    simpa [block,Int.toNat_of_nonneg hi] using h
  rfl

variable [MeasurableSpace A]
variable (g : Coding A I) (v : J → Path A) (a : Path A → ℕ) (n k : ℕ)

def sample (x : Path A) : ℕ × (J × I → ℤ) :=
  (a x,fun ji => g.label 0 (a x+k) (insertTail n x (v ji.1)) ji.2)

theorem sample_depends (ha : Depends n a) : Depends n (sample g v a n k) := by
  intro x y e
  apply Prod.ext (ha e)
  funext ji
  simp only [sample,Coding.label,ha e,g.future _ _ (insert_depends n (v ji.1) e)]

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

def report : Cells (Path A) :=
  let r := fun w : Word A n => sample g v a n k (extend w)
  byLabel (fun x => r (block 0 n x)) (fun z => prefix_measurable (fun w => r w = z))
    ((finite_range r).subset (by rintro _ ⟨x,rfl⟩; exact mem_range_self _))

theorem report_seen : (words A n).refines (report g v a n k) :=
  fun _ _ h => congrArg (fun w => sample g v a n k (extend w)) h

theorem report_eq (ha : Depends n a) (x y : Path A) :
    y ∈ (report g v a n k).atPoint x ↔ sample g v a n k y = sample g v a n k x := by
  have e (z : Path A) := sample_depends g v a n k ha (read_extend (block 0 n z))
  change sample g v a n k (extend (block 0 n y)) = sample g v a n k (extend (block 0 n x)) ↔ _
  rw [e,e]

variable [Fintype I]

theorem report_iff (ha : Depends n a) (x y : Path A) :
    y ∈ (report g v a n k).atPoint x ↔ a y = a x ∧
      ∀ j : J, insertTail n y (v j) ∈ (g.cell 0 (a x+k)).atPoint (insertTail n x (v j)) := by
  rw [report_eq g v a n k ha]
  constructor
  · intro e
    have tag : a y = a x := congrArg Prod.fst e
    refine ⟨tag,fun j => g.cell_iff.mpr fun i => ?_⟩
    have d := congrFun (congrArg Prod.snd e) (j,i)
    simpa only [sample,Coding.label,tag] using d
  rintro ⟨tag,e⟩
  apply Prod.ext tag
  funext ji
  simp only [sample,Coding.label,tag]
  exact g.cell_iff.mp (e _) _

theorem report_nested (ha : Depends n a) {k l : ℕ} (le : k ≤ l) :
    (report g v a n l).refines (report g v a n k) := by
  intro x y h
  obtain ⟨same,cells⟩ := (report_iff g v a n l ha x y).mp h
  exact (report_iff g v a n k ha x y).mpr
    ⟨same,fun j => (g.scales 0).nested (Nat.add_le_add_left le (a x)) _ (cells j)⟩

end CutOverlaps.Lorentz.Core
end

/-! Integer coordinates for a refinement and the finite number of new digits per coordinate. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Core
open Components Phase Cells Angles
variable {A I J : Type*}
open Step
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (g : Coding A I) (v : J → Path A) (a : Path A → ℕ) (n : ℕ)

def name (k : ℕ) (x : Path A) : Option (J × I) → ℤ
  | none => a x
  | some z => (sample g v a n k x).2 z

theorem name_eq (ha : Depends n a) (k : ℕ) (x y : Path A) :
    y ∈ (report g v a n k).atPoint x ↔ name g v a n k y = name g v a n k x := by
  rw [report_eq g v a n k ha]
  constructor
  · intro e
    funext i
    cases i with
    | none => exact congrArg (fun z => (z.1:ℤ)) e
    | some z => exact congrFun (congrArg Prod.snd e) z
  intro e
  apply Prod.ext
  · exact Nat.cast_injective (R := ℤ) (congrFun e none)
  exact funext fun z => congrFun e (some z)

variable [Fintype I]

theorem name_count (ha : Depends n a) (k b : ℕ) (x y : Path A)
    (same : y ∈ (report g v a n k).atPoint x) (i) :
    name g v a n (k+b) x i ≤ name g v a n (k+b) y i + ((2^b:ℕ):ℤ) := by
  obtain ⟨tag,cells⟩ := (report_iff g v a n k ha x y).mp same
  cases i with
  | none => simp only [name,tag]; exact le_add_of_nonneg_right (by positivity)
  | some z =>
    simp only [name,sample,Coding.label,tag,←Nat.add_assoc]
    apply neighbor
    have e := Coding.within_of_cell (cells z.1) z.2
    rw [period_add,Nat.cast_pow,Nat.cast_ofNat,mul_left_comm,TestGeometry.cancel_period,mul_one]
    exact e

theorem name_apart (ha : Depends n a) (k b : ℕ) (x y : Path A)
    (same : y ∈ (report g v a n k).atPoint x) (i)
    (diff : name g v a n (k+b) y i + 1 < name g v a n (k+b) x i) :
    ∃ j t, period (a x+k+b) <
      |g.value (insertTail n x (v j)) t - g.value (insertTail n y (v j)) t| := by
  have tag := ((report_iff g v a n k ha x y).mp same).1
  cases i with
  | none => simp [name,tag] at diff
  | some z =>
    simp only [name,sample,Coding.label,tag,←Nat.add_assoc] at diff
    exact ⟨z.1,z.2,lt_of_not_ge fun e => diff.not_ge (neighbor_le e)⟩

end CutOverlaps.Lorentz.Core
end

/-! A cell of the observed endpoint leaves at most a linear list of level tags and a bounded list of offsets. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Core
open Components Phase Cells Angles
variable {A I J : Type*}

variable [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
  [Fintype I] [Fintype J]
  (g : Coding A I) (v : J → Path A) (a : Path A → ℕ) (n : ℕ)

theorem tag_lists (ha : Depends n a) (b C : ℕ) (cap : ∀ x, a x ≤ b)
    (near : ∀ y j i, |g.value y i - g.value (insertTail n y (v j)) i| ≤ C * period (a y)) :
    Lists (report g v a n 0) (g.cell 0 b) ((b+1)*boxes (J × I) C) := by
  intro x
  let S (e : Fin (b+1) × (J × I → Fin (2*C+1))) :=
    {y | sample g v a n 0 y = (e.1.val,fun ji =>
      g.label 0 e.1.val x ji.2 + ((e.2 ji).val:ℤ) - C)}
  refine ⟨Finset.univ.image S,Finset.card_image_le.trans ?_,?_⟩
  · simp [boxes]
  intro y hy
  let z (ji : J × I) := g.label 0 (a y) x ji.2
  let w (ji : J × I) := g.label 0 (a y) (insertTail n y (v ji.1)) ji.2
  have cell (ji : J × I) : g.label 0 (a y) y ji.2 = z ji :=
    nested (cap y) (g.cell_iff.mp hy ji.2)
  have lo (ji : J × I) : z ji ≤ w ji + C := by
    rw [←cell ji]
    exact neighbor (near y ji.1 ji.2)
  have hi (ji : J × I) : w ji ≤ z ji + C := by
    rw [←cell ji]
    exact neighbor (by rw [abs_sub_comm]; exact near y ji.1 ji.2)
  let e (ji : J × I) : Fin (2*C+1) :=
    ⟨(w ji + C - z ji).toNat,by have := hi ji; omega⟩
  have eq : (sample g v a n 0 y).2 = fun ji => z ji + ((e ji).val : ℤ) - C := by
    funext ji
    change w ji = _
    have := lo ji
    dsimp only [e]
    omega
  refine Finset.mem_image.mpr ⟨(⟨a y,Nat.lt_succ_iff.mpr (cap y)⟩,e),Finset.mem_univ _,?_⟩
  ext u
  rw [report_eq g v a n 0 ha]
  have label : sample g v a n 0 y = (a y,fun ji => z ji + ((e ji).val : ℤ) - C) :=
    Prod.ext rfl eq
  rw [label]
  rfl

end CutOverlaps.Lorentz.Core
end

/-! Fixed-length steps in the grid of product samples. Each test may read farther down the tree. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts Filter Topology
open scoped RealInnerProductSpace Classical
namespace CutOverlaps.Lorentz.Core
open Components Phase Cells Angles
variable {A I J : Type*}
open Step
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (g : Coding A I) (v : J → Path A) (a : Path A → ℕ) (n : ℕ)
variable [Fintype I] [Fintype J]
  (μ : Measure (Path A)) [IsProbabilityMeasure μ] (O : Cells (Path A))

def distinguishes (s b d : ℕ) (γ : ℝ) : Prop :=
  ∀ k ≥ s, ∀ x y, y ∈ (report g v a n k).atPoint x →
    0 < μ.real ((report g v a n (k+d*b)).atPoint x) →
    0 < μ.real ((report g v a n (k+d*b)).atPoint y) →
    ∀ j t, period (a x+k+b) <
      |g.value (insertTail n x (v j)) t - g.value (insertTail n y (v j)) t| →
    gapTest μ O (report g v a n (k+d*b)) γ x y

def sampleOverhead (J I : Type*) [Fintype J] [Fintype I] := overhead (Option (J × I))

def sampleFactor (J I : Type*) [Fintype J] [Fintype I] (b d : ℕ) (γ : ℝ) :=
  chargeFactor (Option (J × I)) (2^b) γ * d

theorem bands (ha : Depends n a) {s b d : ℕ} {γ : ℝ} (p : 0 < γ) (unit : γ ≤ 1)
    (test : distinguishes g v a n μ O s b d γ) (h : ℕ) :
    Cells.entropy μ univ (report g v a n (s+h*b)) (report g v a n s) ≤
      h * sampleOverhead J I + sampleFactor J I b d γ *
        cmi μ (words A n) O (report g v a n s) := by
  let R (i : ℕ) := report g v a n (s+i*b)
  have nest : ∀ {i j}, i ≤ j → (R j).refines (R i) :=
    fun {_ _} e => report_nested _ _ _ _ ha (Nat.add_le_add_left (Nat.mul_le_mul_right b e) s)
  have read (i : ℕ) : (words A n).refines (R i) := report_seen _ _ _ _ _
  have nn : 0 ≤ chargeFactor (Option (J × I)) (2^b) γ :=
    div_nonneg (fee_nn _ _) (reward_pos one_pos p).le
  have step (i : ℕ) (_ : i < h) :
      Cells.entropy μ univ (R (i+1)) (R i) ≤ overhead (Option (J × I)) +
        chargeFactor (Option (J × I)) (2^b) γ * cmi μ (R (i+d)) O (R i) := by
    have le := nest (Nat.le_add_right i d)
    unfold R at *
    rw [Nat.add_mul,one_mul,←Nat.add_assoc,Nat.add_mul,←Nat.add_assoc]
    rw [Nat.add_mul,←Nat.add_assoc] at le
    refine box_charge μ le p unit _ _ (name_eq g v a n ha _) _
      (name_count g v a n ha _ b) ?_
    intro x y same px py z far
    obtain ⟨j,t,diff⟩ := name_apart g v a n ha _ b x y same z far
    exact test _ (Nat.le_add_right _ _) x y same px py j t diff
  simpa only [R,Nat.zero_mul,Nat.add_zero,sampleOverhead,sampleFactor] using
    windows μ R nest read O h d nn step

end CutOverlaps.Lorentz.Core
end

/-! A representative tail locates the entire image at the scale of the observed product. -/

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
    (ho : o ∈ Ω)
variable [Nonempty A] [Nontrivial E] {T : Finset (UnitVector E)}
  (fine : resolves T) {J : Type*} (v : J → Path A)

open Angles

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nontrivial E] [Nonempty A] [Fintype A] in
include q ho in
theorem insert_point (n : ℕ) (x v : Path A) :
    point f o (insertTail n x v) = evaluate (multiply f n x).act (point f o v) := by
  rw [← q.prefix_point ho n (insertTail n x v),multiply_depends f n (insert_block n x v),
    future _ _ (insert_shift n x v)]

omit [MeasurableSpace E] [BorelSpace E] in
include q ho in
theorem close_position (n : ℕ) (x v : Path A) :
    dist (point f o x) (point f o (insertTail n x v)) ≤
      q.radiusFactor * max 1 q.c.constant * period (level f o n x) :=
  (q.word_locates ho n x _ (insert_block n x v)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((q.magnitude_bounds ho n x).1.trans (q.level_upper ho n x)) q.radiusFactor_nn)

def positions (q : Core Ω f) (ho : o ∈ Ω) (N : ℕ) (T : Finset (UnitVector E))
    (v : J → Path A) (n k : ℕ) :=
  report (q.readings ho N T) v (level f o n) n k

omit [Nontrivial E] in
theorem positions_seen (N : ℕ) (T : Finset (UnitVector E)) (n k : ℕ) :
    (words A n).refines (q.positions ho N T v n k) := report_seen _ _ _ _ _

omit [Nontrivial E] in
theorem positions_nested (N : ℕ) (T : Finset (UnitVector E)) (n : ℕ)
    {k l : ℕ} (le : k ≤ l) :
    (q.positions ho N T v n l).refines (q.positions ho N T v n k) :=
  report_nested _ _ _ _ (level_depends _ _ _) le

omit [Nontrivial E] in
include fine in
theorem samples_close (N n k : ℕ) (x y : Path A)
    (same : y ∈ (q.positions ho N T v n k).atPoint x) :
    level f o n y = level f o n x ∧
      ∀ j, dist (evaluate (multiply f n x).act (point f o (v j)))
        (evaluate (multiply f n y).act (point f o (v j))) ≤ 2*period (level f o n x+k) := by
  obtain ⟨tag,entry⟩ := (report_iff (q.readings ho N T) v _ n k (level_depends f o n) x y).mp same
  refine ⟨tag,fun j => ?_⟩
  rw [← q.insert_point ho,← q.insert_point ho]
  exact q.near_grid ho fine N _ (entry j)

end Core
end CutOverlaps.Lorentz
end
