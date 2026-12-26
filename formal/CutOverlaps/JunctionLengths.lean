import CutOverlaps.JunctionSpelling

/-! A geometric prefix for the length and uniform letters. This bounds
the entropy of any random finite word by an affine function of its
mean length, without independence or higher moments. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

namespace Report
variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] [Nonempty A]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

abbrev Text (A : Type*) := Σ n, Word A n

def guess (w : Text A) := (1/2:ℝ) ^ (w.1+1) / (Fintype.card A:ℝ) ^ w.1

theorem guess_pos (w : Text A) : 0 < guess w := by
  have p : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold guess
  positivity

theorem guess_sum (A : Type*) [Fintype A] [Nonempty A] : HasSum (guess (A := A)) 1 := by
  have row (n : ℕ) : ∑' a : Word A n, guess ⟨n,a⟩ = (1/2:ℝ) ^ (n+1) := by
    simp only [tsum_fintype,guess,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Word,
      Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
    have p : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
    exact mul_div_cancel₀ _ (by positivity)
  have g : HasSum (fun n : ℕ => (1/2:ℝ) ^ (n+1)) 1 := by
    have l := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_right
      (1/2:ℝ)
    norm_num [pow_succ] at l ⊢
    exact l
  have l : Summable (guess (A := A)) := by
    refine (summable_sigma_of_nonneg (fun w => (guess_pos w).le)).mpr
      ⟨fun _ => (hasSum_fintype _).summable,?_⟩
    simpa only [row] using g.summable
  apply l.hasSum_iff.mpr
  simpa only [l.tsum_sigma,row] using g.tsum_eq

theorem guess_price (w : Text A) :
    bits (guess w) = 1 + (1 + Scheme.symbol A) * w.1 := by
  have p : 0 < (Fintype.card A:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [guess,bits,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    one_div,Real.log_inv,Nat.cast_add,Nat.cast_one,Scheme.symbol]
  field_simp [log_two_pos.ne']
  ring

theorem word_price (X : Report Ω (List A))
    (it : Integrable (fun x => ((X x).length : ℝ)) μ) :
    FiniteCost μ X ∧ H μ X ≤ 1 + (1 + Scheme.symbol A) * ∫ x, ((X x).length : ℝ) ∂μ := by
  let Y := X.post (fun w => (⟨w.length,w.get⟩ : Text A))
  let c := 1 + Scheme.symbol A
  have ii : Integrable (fun x => 1 + c * ((X x).length:ℝ)) μ :=
    (integrable_const _).add (it.const_mul c)
  obtain ⟨cost,h⟩ := predict (X := Y) (fun w => (guess_pos w).le) (guess_sum A) ii
    (Eventually.of_forall (fun x => ⟨guess_pos _,guess_price _⟩))
  rw [integral_add (integrable_const _) (it.const_mul c),integral_const,probReal_univ,
    one_smul,integral_const_mul] at h
  have read : ∀ x, List.ofFn (Y x).2 = X x := fun x => List.ofFn_get (X x)
  obtain ⟨ok,le⟩ := finer (Y := X) cost (Eventually.of_forall fun x => Eventually.of_forall
    fun y e => by rw [←read y,e,read])
  exact ⟨ok,le.trans h⟩

end Report

end CutOverlaps.History.Junction
end

/-! Packing representatives from one fixed block length. Averaging
the starting residue uses the original shift and does not assume that
a power of it is ergodic. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {a n m : ℕ} {g : ℕ → ℝ}

theorem many (hit : ∀ l, d.priced ν l a (g l)) (m : ℕ) (l : ℕ) :
    d.priced ν l (m*a) (∑ i ∈ Finset.range m, g (l+i*a)) := by
  induction m with
  | zero =>
    simp only [zero_mul,Finset.range_zero,Finset.sum_empty]
    simpa using d.raw_price ν l 0
  | succ m ih =>
    rw [Nat.succ_mul,Finset.sum_range_succ]
    exact d.concatenate ih (hit _)

theorem path_price (ac : ν ≪ p.μ) (hit : ∀ l, d.priced ν l a (g l))
    (m n r : ℕ) (le : r + m*a ≤ n) :
    d.charge ν n ≤ (n - m*a : ℕ) * symbol A + ∑ i ∈ Finset.range m, g (r+i*a) := by
  have initial := d.raw_price ν 0 r
  have packets := d.many hit m (0+r)
  have tail := d.raw_price ν (0+(r+m*a)) (n-(r+m*a))
  have b := d.concatenate (d.concatenate initial packets) tail
  rw [Nat.add_sub_of_le le,zero_add] at b
  apply d.infer_price ac
  refine d.higher b ?_
  rw [Nat.cast_sub le,Nat.cast_sub (by omega : m*a ≤ n),Nat.cast_add]
  exact le_of_eq (by ring)

theorem residues (m a : ℕ) (g : ℕ → ℝ) :
    ∑ r ∈ Finset.range a, ∑ i ∈ Finset.range m, g (r+i*a) =
      ∑ i ∈ Finset.range (m*a), g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ,Finset.sum_add_distrib,ih,Nat.succ_mul,
      Finset.sum_range_add]
    exact congrArg (_ + ·) (Finset.sum_congr rfl (fun r _ => congrArg g (add_comm r (m*a))))

theorem packed (ac : ν ≪ p.μ) (hit : ∀ l, d.priced ν l a (g l))
    (nn : ∀ i, 0 ≤ g i) (a0 : 0 < a) (ha : a ≤ n) :
    (a:ℝ) * d.charge ν n ≤ a * (2*a*symbol A) + ∑ i ∈ Finset.range n, g i := by
  let m := n / a - 1
  have eqn : m*a + a = n/a*a := by
    rw [←Nat.succ_mul,show m.succ = n/a from Nat.sub_add_cancel
      (show 1 ≤ n/a from (Nat.le_div_iff_mul_le a0).mpr (by simpa using ha))]
  have low : m*a+a ≤ n := eqn.trans_le (Nat.div_mul_le_self _ _)
  have high : n < m*a+a+a := by rw [eqn]; exact Nat.lt_div_mul_add a0
  have e (r : ℕ) (hr : r ∈ Finset.range a) :
      d.charge ν n ≤ 2*a*symbol A + ∑ i ∈ Finset.range m, g (r+i*a) := by
    have h := Finset.mem_range.mp hr
    apply (d.path_price ac hit m n r (by omega)).trans
    have c : (↑(n-m*a):ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast (show n-m*a ≤ 2*a by omega)
    exact add_le_add (mul_le_mul_of_nonneg_right c (symbol_nn A)) le_rfl
  have b := Finset.sum_le_sum e
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,Finset.card_range,
    nsmul_eq_mul,nsmul_eq_mul,residues] at b
  exact b.trans (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : m*a ≤ n)) (fun i _ _ => nn i)))

end Scheme

end CutOverlaps.History.Junction
end

/-! First-return Lyapunov normalization for original similarities.
All exponents here use natural logarithms. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

def factor (ρ : A → ℝ) (w : List A) := (w.map ρ).prod

def chi (p : Law A) (ρ : A → ℝ) := ∫ x, -Real.log (ρ (x 0)) ∂p.μ

variable {ρ : A → ℝ}

omit [MeasurableSpace A] in
theorem factor_pos (pos : ∀ i, 0 < ρ i) (w : List A) : 0 < factor ρ w := by
  induction w with
  | nil => exact one_pos
  | cons a w ih => exact mul_pos (pos a) ih

omit [MeasurableSpace A] in
theorem factor_small (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1)
    (w : List A) (live : 0 < w.length) : factor ρ w < 1 := by
  induction w with
  | nil => exact False.elim (lt_irrefl _ live)
  | cons a w ih =>
    have le : factor ρ w ≤ 1 := by
      by_cases e : w = []
      · rw [e]; exact le_rfl
      exact (ih (List.length_pos_iff.mpr e)).le
    exact (mul_lt_mul_of_pos_right (small a) (factor_pos pos w)).trans_le
      ((one_mul (factor ρ w)).le.trans le)

omit [MeasurableSpace A] in
theorem logarithm (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) (w : List A) :
    ENNReal.ofReal (-Real.log (factor ρ w)) =
      charge (fun a => ENNReal.ofReal (-Real.log (ρ a))) w := by
  induction w with
  | nil => simp [factor,charge]
  | cons a w ih =>
    have l : 0 ≤ -Real.log (factor ρ w) := by
      by_cases e : w = []
      · simp [e,factor]
      exact (neg_pos.mpr (Real.log_neg (factor_pos pos _)
        (factor_small pos small _ (List.length_pos_iff.mpr e)))).le
    change ENNReal.ofReal (-Real.log (ρ a * factor ρ w)) = _ + _
    rw [Real.log_mul (pos a).ne' (factor_pos pos w).ne',neg_add,
      ENNReal.ofReal_add (neg_pos.mpr (Real.log_neg (pos a) (small a))).le l,ih]
    rfl

variable [MeasurableSingletonClass A] [Fintype A]

theorem integrable_cost (p : Law A) (g : A → ℝ) : Integrable (fun x => g (x 0)) p.μ := by
  refine Integrable.of_bound ((measurable_of_countable g).comp
    (measurable_pi_apply 0)).aestronglyMeasurable (∑ a, ‖g a‖) ?_
  exact Eventually.of_forall fun x => Finset.single_le_sum (f := fun a => ‖g a‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ (x 0))

theorem chi_pos (p : Law A) (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) : 0 < chi p ρ := by
  have h (x : Path A) : 0 < -Real.log (ρ (x 0)) :=
    neg_pos.mpr (Real.log_neg (pos _) (small _))
  apply (integral_pos_iff_support_of_nonneg (fun x => (h x).le)
    (integrable_cost p (fun i => -Real.log (ρ i)))).mpr
  have e : Function.support (fun x : Path A => -Real.log (ρ (x 0))) = univ :=
    Set.eq_univ_of_forall fun x => (h x).ne'
  rw [e,measure_univ]
  exact one_pos

end Trip

end CutOverlaps.History.Junction
end

/-! The side of the deterministic cut and the intervening raw letters. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

def side (n t : ℕ) : Bool := decide (n ≤ t)
def scrap (n t : ℕ) (x : Path A) :=
  if n ≤ t then chunk (t-n) (shift n x) else chunk (n-t) (shift t x)

omit [MeasurableSpace A] in
theorem scrap_size (n t : ℕ) (x : Path A) :
    ((scrap n t x).length : ℝ) = |(t:ℝ) - n| := by
  unfold scrap
  split_ifs with h
  · rw [length_chunk,Nat.cast_sub h,abs_of_nonneg
      (sub_nonneg.mpr (by exact_mod_cast h : (n:ℝ) ≤ t))]
  have g := le_of_not_ge h
  rw [length_chunk,Nat.cast_sub g,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (by exact_mod_cast g : (t:ℝ) ≤ n))]

def sign (p : Law A) (s k n : ℕ) : Report (Path A) Bool :=
  (Report.point (clock_m p s k)).post (side n)

variable [Countable A] [MeasurableSingletonClass A]

def residue (p : Law A) (s k n : ℕ) : Report (Path A) (List A) where
  read x := scrap n (clock p s k x) x
  row w := by
    have e : {x : Path A | scrap n (clock p s k x) x = w} =
        ⋃ t, {x | clock p s k x = t} ∩ {x | scrap n t x = w} := by
      ext x
      simp
    rw [e]
    apply MeasurableSet.iUnion
    intro t
    apply MeasurableSet.inter (measurableSet_eq_fun (clock_m p s k) measurable_const)
    unfold scrap
    by_cases h : n ≤ t
    · simp only [if_pos h]
      exact measurable_shift n (chunk_m _ (fun u => u = w))
    simp only [if_neg h]
    exact measurable_shift t (chunk_m _ (fun u => u = w))

def extra (p : Law A) (s k n : ℕ) := (sign p s k n).pair (residue p s k n)

theorem extra_eq (p : Law A) (s k n : ℕ) (x : Path A) :
    extra p s k n x = (side n (clock p s k x),scrap n (clock p s k x) x) := rfl

end Trip

end CutOverlaps.History.Junction
end

/-! Concatenate nonempty return words on the future side. The
arbitrary past filler will never be read by a causal code. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

def initial (u : Path (Trip p s)) (k : ℕ) := serial (chunk k u)

theorem initial_add (u : Path (Trip p s)) (k m : ℕ) :
    initial u (k+m) = initial u k ++ initial (shift k u) m := by
  simp only [initial,chunk_add,serial,List.map_append,List.flatten_append]

theorem initial_one (u : Path (Trip p s)) : initial u 1 = (u 0).word := by
  simp [initial,chunk_one,serial]

theorem long (u : Path (Trip p s)) (k : ℕ) : k ≤ (initial u k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [initial_add,initial_one,List.length_append]
    exact Nat.add_le_add ih ((shift k u) 0).occurs.1

theorem includes (u : Path (Trip p s)) {k m : ℕ} (h : k ≤ m) :
    (initial u k).IsPrefix (initial u m) :=
  ⟨initial (shift k u) (m-k),by rw [←initial_add,Nat.add_sub_of_le h]⟩

def expand (u : Path (Trip p s)) : Path A :=
  fun i => (initial u (i.toNat+1))[i.toNat]'(long u (i.toNat+1))

theorem letter (u : Path (Trip p s)) {k i : ℕ} (h : i < (initial u k).length) :
    expand u i = (initial u k)[i] := by
  simp only [expand,Int.toNat_natCast]
  rcases le_total (i+1) k with le|le
  · exact (includes u le).getElem (long u (i+1))
  exact ((includes u le).getElem h).symm

theorem beginning (u : Path (Trip p s)) :
    chunk (u 0).word.length (expand u) = (u 0).word := by
  apply List.ext_getElem (length_chunk _ _)
  intro i _ h
  simp only [chunk,List.getElem_ofFn]
  have e := letter u (k := 1) (i := i) (by rwa [initial_one])
  simpa only [initial_one] using e

theorem rest (u : Path (Trip p s)) :
    future (shift (u 0).word.length (expand u)) = future (expand (shift 1 u)) := by
  funext i
  rw [future_at,future_at]
  change expand u (i+(↑(u 0).word.length:ℤ)) = _
  have h : i < (initial (shift 1 u) (i+1)).length := long _ _
  have h' : i+(u 0).word.length < (initial u (1+(i+1))).length := by
    rw [initial_add,initial_one,List.length_append,Nat.cast_one]
    omega
  rw [←Nat.cast_add,letter u h',letter _ h]
  simp only [initial_add u 1,initial_one,List.getElem_append_right (Nat.le_add_left _ _),
    Nat.add_sub_cancel,Nat.cast_one]

end Trip

end CutOverlaps.History.Junction
end

/-! Integrability of the induced single-letter information. This is
a consequence of the finite original alphabet and Kac's identity. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

variable [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

def first (p : Law A) (s : ℕ) : Report (Path (Trip p s)) (Trip p s) :=
  Report.point (measurable_pi_apply 0)

omit [Nonempty A] in
theorem length_int (hs : s ∈ p.active) :
    Integrable (fun u => ((u 0).word.length : ℝ)) (induced hs).μ := by
  have m : Measurable (fun u : Path (Trip p s) => ((u 0).word.length:ℝ)) :=
    (measurable_of_countable (fun i : Trip p s => (i.word.length:ℝ))).comp
      (measurable_pi_apply 0)
  refine ⟨m.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => Nat.cast_nonneg _)).mpr ?_⟩
  simp only [ENNReal.ofReal_natCast,mean_length hs]
  exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hs)

theorem paid (hs : s ∈ p.active) :
    Report.FiniteCost (induced hs).μ (first p s) := by
  have cost := (Report.word_price (μ := (induced hs).μ) ((first p s).post word)
    (length_int hs)).1
  exact (Report.finer cost (Y := first p s) (Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ h => ext h)).1

end Trip

end CutOverlaps.History.Junction
end

/-! Charging a length-a block under a fixed conditioning event by
its original information. The charges average to the original price. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : Measure (Path A)} [IsProbabilityMeasure ν]

variable {B : Set (Path A)} {a : ℕ} {c : ℝ}

def forecast (ν : Measure (Path A)) (a l : ℕ) :=
  ∫ x, Report.info p.μ (d.representative a) (shift l x) ∂ν

omit [Nonempty A] in
theorem forecast_nn (ν : Measure (Path A)) (a l : ℕ) :
    0 ≤ d.forecast ν a l :=
  integral_nonneg (fun _ => Report.bits_nn p.μ _ _)

theorem priced_event (m : MeasurableSet B) (live : p.μ B ≠ 0) (a l : ℕ) :
    let ν := ProbabilityTheory.cond p.μ B
    d.priced ν l a (d.forecast ν a l) := by
  refine ⟨d.representative a,d.canonical a,?_⟩
  have le := (Report.price_event m live
    (Report.uniform p.μ ((d.representative a).pull (p.moves l).measurable)).1).2
  simp only [Report.info_pull (p.moves l)] at le
  exact le

theorem average_price (live : p.μ B ≠ 0) (a : ℕ) :
    let ν := ProbabilityTheory.cond p.μ B
    Tendsto (fun n => (∑ i ∈ Finset.range n, d.forecast ν a i) / n)
      atTop (𝓝 (d.free p.μ a)) := by
  let f := Report.info p.μ (d.representative a)
  have it : Integrable f p.μ := (Report.uniform p.μ (d.representative a)).1
  have lim := Average.on_event p.erg (Report.info_m p.μ _) it
    (fun _ => Report.bits_nn p.μ _ _) live
  apply lim.congr'
  refine Eventually.of_forall fun n => ?_
  have ip (i : ℕ) : Integrable (fun x => f (shift i x)) (ProbabilityTheory.cond p.μ B) :=
    ((p.moves i).integrable_comp_of_integrable it).restrict.smul_measure
      (ENNReal.inv_ne_top.mpr live)
  simp only [Average.avg,Drift.path_total,integral_div]
  exact congrArg (fun q : ℝ => q / n) (integral_finset_sum (Finset.range n) (fun i _ => ip i))

theorem upper_charge (m : MeasurableSet B) (live : p.μ B ≠ 0) (a0 : 0 < a)
    (less : d.free p.μ a / a < c) :
    ∀ᶠ n : ℕ in atTop, d.charge (ProbabilityTheory.cond p.μ B) n / n < c := by
  let ν := ProbabilityTheory.cond p.μ B
  haveI : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure live
  have ev := (tendsto_const_nhds (x := (a:ℝ) * (2*a*symbol A))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim := (ev.add (d.average_price live a)).div_const (a:ℝ)
  rw [zero_add] at lim
  filter_upwards [lim.eventually (gt_mem_nhds less),eventually_ge_atTop a] with n h ge
  apply lt_of_le_of_lt _ h
  rw [←add_div,div_right_comm]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < (a:ℝ))).mpr ?_)
    (Nat.cast_nonneg _)
  rw [mul_comm]
  exact d.packed ProbabilityTheory.cond_absolutelyContinuous (d.priced_event m live a)
    (d.forecast_nn ν a) a0 ge

end Scheme

end CutOverlaps.History.Junction
end

/-! Endpoints can have infinite joint entropy. Uniform tightness follows
from stationarity, also under conditioning on a fixed positive event. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

variable {B : Set (Path A)} {a : ℕ} {c : ℝ}

def tail (p : Law A) (m : ℕ) := {x | m ≤ p.state x}

theorem tail_m (p : Law A) (m : ℕ) : MeasurableSet (tail p m) :=
  measurableSet_le measurable_const p.state_m

theorem vanishing (p : Law A) : Tendsto (fun m => p.μ.real (tail p m)) atTop (𝓝 0) := by
  have l := tendsto_measure_iInter_atTop (μ := p.μ) (s := tail p)
    (fun m => (tail_m p m).nullMeasurableSet) (fun _ _ le _ h => le.trans h)
    ⟨0,measure_ne_top _ _⟩
  have e : (⋂ m, tail p m) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun x h => (Nat.not_succ_le_self _) (mem_iInter.mp h (p.state x + 1))
  rw [e, measure_empty] at l
  simpa only [Function.comp_def,Measure.real_def,ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp l

def box (m : ℕ) := (Finset.range m).product (Finset.range m)

theorem exposure (p : Law A) (m n : ℕ) :
    p.μ.real ((ends p n).outside (box m)) ≤ 2*p.μ.real (tail p m) := by
  have sub : (ends p n).outside (box m) ⊆ tail p m ∪ shift n ⁻¹' tail p m := by
    intro x hx
    change ¬ ((p.state x,p.state (shift n x)) ∈ (Finset.range m).product (Finset.range m)) at hx
    change m ≤ p.state x ∨ m ≤ p.state (shift n x)
    apply or_iff_not_imp_left.mpr
    intro h
    apply le_of_not_gt
    intro h'
    exact hx (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (lt_of_not_ge h),Finset.mem_range.mpr h'⟩)
  apply (measureReal_mono sub).trans
  apply (measureReal_union_le _ _).trans
  rw [(p.moves n).measureReal_preimage (tail_m p m).nullMeasurableSet,two_mul]

theorem extra (m : MeasurableSet B) (k n : ℕ) :
    (ProbabilityTheory.cond p.μ B).real ((ends p n).outside (box k)) ≤
      (p.μ.real B)⁻¹ * (2 * p.μ.real (tail p k)) := by
  rw [Measure.real_def,ProbabilityTheory.cond_apply m,ENNReal.toReal_mul,ENNReal.toReal_inv]
  exact mul_le_mul_of_nonneg_left ((measureReal_mono inter_subset_right).trans
    (exposure p k n)) (inv_nonneg.mpr ENNReal.toReal_nonneg)

end Scheme

end CutOverlaps.History.Junction
end

/-! The positive-letter contraction rates of the induced system.
Both the integrability and the exact scale follow from Kac. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

variable {ρ : A → ℝ}

def ratio (ρ : A → ℝ) (i : Trip p s) := factor ρ i.word

theorem ratio_pos (pos : ∀ i, 0 < ρ i) (i : Trip p s) : 0 < ratio ρ i :=
  factor_pos pos i.word

theorem ratio_small (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1)
    (i : Trip p s) : ratio ρ i < 1 := factor_small pos small i.word i.occurs.1

variable [Fintype A] [MeasurableSingletonClass A]

theorem lyapunov (hs : s ∈ p.active) (pos : ∀ i, 0 < ρ i) (small : ∀ i, ρ i < 1) :
    Integrable (fun u => -Real.log (ratio ρ (u 0))) (induced hs).μ ∧
    chi (induced hs) (ratio ρ) = chi p ρ * Trip.scale p s := by
  let g := fun a => -Real.log (ρ a)
  let h := fun i : Trip p s => -Real.log (ratio ρ i)
  have m : AEStronglyMeasurable (fun u => h (u 0)) (induced hs).μ :=
    ((measurable_of_countable h).comp (measurable_pi_apply 0)).aestronglyMeasurable
  have nn : 0 ≤ᶠ[ae (induced hs).μ] (fun u => h (u 0)) :=
    Eventually.of_forall fun _ => (neg_pos.mpr (Real.log_neg (ratio_pos pos _)
      (ratio_small pos small _))).le
  have raw : 0 ≤ᶠ[ae p.μ] (fun x => g (x 0)) := Eventually.of_forall fun _ =>
    (neg_pos.mpr (Real.log_neg (pos _) (small _))).le
  have e : (∫⁻ u, ENNReal.ofReal (h (u 0)) ∂(induced hs).μ) =
      (p.μ (p.cell s))⁻¹ * ∫⁻ x, ENNReal.ofReal (g (x 0)) ∂p.μ := by
    simp only [h,ratio,logarithm pos small]
    exact charge_integral hs (fun a => ENNReal.ofReal (g a))
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal nn).mpr ?_⟩,?_⟩
  · rw [e]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hs))
      ((hasFiniteIntegral_iff_ofReal raw).mp (integrable_cost p g).hasFiniteIntegral)
  change (∫ u, h (u 0) ∂(induced hs).μ) = (∫ x, g (x 0) ∂p.μ) * Trip.scale p s
  rw [integral_eq_lintegral_of_nonneg_ae nn m,e,
    integral_eq_lintegral_of_nonneg_ae raw (integrable_cost p g).aestronglyMeasurable,
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm]
  rfl

end Trip

end CutOverlaps.History.Junction
end

/-! A direct two-part code for the mismatch between clocks has
sublinear entropy. Only one return-length moment is needed. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

open Visit
namespace Trip

variable [Fintype A] [MeasurableSingletonClass A] [Nonempty A]

def allowance (p : Law A) (s k n : ℕ) :=
  2 + (1 + Scheme.symbol A) * ∫ x, error p s k n x ∂p.atState s

theorem extra_price (hs : s ∈ p.active) (k n : ℕ) :
    Report.FiniteCost (p.atState s) (extra p s k n) ∧
      Report.H (p.atState s) (extra p s k n) ≤ allowance p s k n := by
  haveI := p.at_prob hs
  have e : (fun x => ((residue p s k n x).length:ℝ)) = error p s k n :=
    funext fun x => scrap_size n _ x
  obtain ⟨c1,b1⟩ := Report.word_price (μ := p.atState s) (residue p s k n)
    (by rw [e]; exact int_error hs k n)
  have b2 := Report.uniform (p.atState s) (sign p s k n)
  obtain ⟨c,b⟩ := Report.combined b2.1 c1
  refine ⟨c,b.trans ((add_le_add b2.2 b1).trans ?_)⟩
  rw [e,Fintype.card_bool,Nat.cast_ofNat,div_self log_two_pos.ne',allowance]
  linarith

omit [MeasurableSingletonClass A] [Nonempty A] in
theorem extra_limit (hs : s ∈ p.active) :
    Tendsto (fun k : ℕ => allowance p s k (target p s k) / k) atTop (𝓝 0) := by
  have a := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [allowance,add_div,mul_div_assoc,mul_zero,zero_add] using
    a.add ((negligible hs).const_mul (1 + Scheme.symbol A))

end Trip

end CutOverlaps.History.Junction
end

/-! Decoding transmits the extra letters and a sign. In the backward
direction the endpoint carrier is recovered by the inverse product.
The encoding itself does not transmit the endpoint labels. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

namespace Scheme
variable (d : Scheme p E) {i j k : ℕ} {u v w a b : List A}

open Trip

def adjust (r : List A) (z : Bool × List A) (x : E) :=
  points d.f r (if z.1 then points d.f z.2 x else (points d.f z.2).symm x)

variable [Countable A]

theorem adjust_forward (r : p.route (p.cell i) (p.cell j) w) (e : d.Same s i a b)
    (x : E) (hx : x ∈ p.room d.Y j) :
    points d.f (a ++ w) x - d.adjust b (true,w) x ∈ d.V s := by
  rw [d.app]
  exact d.same_iff.mp e _ ((d.image r).mpr hx)

theorem adjust_backward (r : p.route (p.cell i) (p.cell j) w)
    (e : d.Same s j (a ++ w) b) (x : E) (hx : x ∈ p.room d.Y i) :
    points d.f a x - d.adjust b (false,w) x ∈ d.V s := by
  have hit : (points d.f w).symm x ∈ p.room d.Y j :=
    (d.image r).mp (by rwa [Equiv.apply_symm_apply])
  have e' := d.same_iff.mp e _ hit
  rw [d.app,Equiv.apply_symm_apply] at e'
  exact e'

def Track (p : Law A) (x : Path A) :=
  ∀ n k : ℕ, p.route (p.cell (p.state (shift n x)))
    (p.cell (p.state (shift (n+k:ℕ) x))) (chunk k (shift n x))

theorem track (p : Law A) (s : ℕ) : ∀ᵐ x ∂p.atState s, Track p x := by
  apply (p.at_iff s).mpr
  have e := ae_all_iff.mpr fun n : ℕ => ae_all_iff.mpr fun k : ℕ =>
    (p.moves n).quasiMeasurePreserving.ae (p.segment k)
  filter_upwards [e] with x hx
  intro _ n k
  simpa only [add_at,Nat.cast_add] using hx n k

def reverse (z : Bool × List A) : Bool × List A := (!z.1,z.2)

theorem adjust_both {n t : ℕ} {x : Path A} (r : Track p x)
    (e : d.Same s (p.state (shift n x)) (chunk n x) a)
    (h : d.Same s (p.state (shift t x)) (chunk t x) b) :
    let z := (side n t,scrap n t x)
    (∀ y ∈ p.room d.Y (p.state (shift t x)), points d.f (chunk t x) y -
      d.adjust a z y ∈ d.V s) ∧
    (∀ y ∈ p.room d.Y (p.state (shift n x)), points d.f (chunk n x) y -
      d.adjust b (reverse z) y ∈ d.V s) := by
  by_cases le : n ≤ t
  · have R := r n (t-n)
    rw [Nat.add_sub_of_le le] at R
    have eq : chunk t x = chunk n x ++ chunk (t-n) (shift n x) :=
      by rw [←chunk_add,Nat.add_sub_of_le le]
    rw [eq] at h
    simp only [side,le,decide_true,scrap,if_pos,reverse,Bool.not_true,eq]
    exact ⟨d.adjust_forward R e,d.adjust_backward R h⟩
  have ge := le_of_not_ge le
  have R := r t (n-t)
  rw [Nat.add_sub_of_le ge] at R
  have eq : chunk n x = chunk t x ++ chunk (n-t) (shift t x) :=
    by rw [←chunk_add,Nat.add_sub_of_le ge]
  rw [eq] at e
  simp only [side,le,decide_false,scrap,if_false,reverse,Bool.not_false,eq]
  exact ⟨d.adjust_backward R e,d.adjust_forward R h⟩

end Scheme

end CutOverlaps.History.Junction
end
