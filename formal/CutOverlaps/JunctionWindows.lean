import CutOverlaps.JunctionGrids

/-! The entropy increase over one interval, with an explicit
uniform error controlled only by the scale losses of a word. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

theorem window_price (v : S.stable p V) (u b : ℝ) (n : ℕ) :
    Mesh.H ((S.measure p).map (proj V)) (u+b) - Mesh.H ((S.measure p).map (proj V)) u ≤
      S.information p V n + Mesh.overhead E (Mesh.width E) +
        Module.finrank ℝ E * ∫ x, S.room_error b (chunk n x) ∂p.μ := by
  let W := reading A n
  let G := Mesh.read (S.project_m V) (u+b)
  let T := Mesh.read (S.project_m V) u
  let X := W.pair (T.pull (p.moves n).measurable)
  let K := Conditional.given p.μ (S.project_m V)
  let P := fun z : List A × Mesh.Index E => proj V (points S.f z.1 (Mesh.center u z.2))
  let g := fun z : List A × Mesh.Index E => S.room_error b z.1
  have cw : FiniteCost p.μ W := WordInfo.finite d.paid n
  have cx := Report.combined cw (cost_pull (p.moves n) (d.grid_finite V u))
  have e : ∀ᵐ x ∂p.μ, dist (S.project V x) (P (X x)) ≤
      Mesh.width E * Real.exp (g (X x)) * Real.exp (-(u+b)) :=
    ae_of_all _ fun x => forecast v u b n x
  have price := Mesh.error_price (S.project_m V) (Mesh.width_pos E).le cx.1
    P g (fun _ => le_max_right _ _) (d.room_integrable n b) e
  have f := Report.finer (Y := W.pair G) price.1 (ae_of_all _ fun _ => ae_of_all _ fun _ h =>
    congrArg (fun z => (z.1.1,z.2)) h)
  have j := K.observe W G cw (d.grid_finite V (u+b)) (fun _ _ h =>
    congrArg (Mesh.key (u+b)) h)
  have a := (mul_le_mul_of_nonneg_right (j.trans f.2) log_two_pos.le).trans price.2
  have r := cx.2
  rw [h_pull (p.moves n)] at r
  have h : (Report.H p.μ G + K.entropy W) * Real.log 2 ≤
      (Report.H p.μ W + Report.H p.μ T) * Real.log 2 +
      (Mesh.overhead E (Mesh.width E) +
        Module.finrank ℝ E * ∫ x, S.room_error b (chunk n x) ∂p.μ) :=
    a.trans (add_le_add (mul_le_mul_of_nonneg_right r log_two_pos.le) le_rfl)
  rw [←path_grid,←path_grid]
  change Report.H p.μ G * Real.log 2 - Report.H p.μ T * Real.log 2 ≤
    (Report.H p.μ W - K.entropy W) * Real.log 2 + _ + _
  linarith only [h]

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Uniform entropy growth over a logarithmic interval of length b.
The bound holds even for grids coarser than the unit grid. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace IntegrableWords
open Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

variable [Countable A] [MeasurableSingletonClass A] [Nonempty A]

variable (d : IntegrableWords p S)
include d

open Mesh Report

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem room_le (n : ℕ) (b : ℝ) :
    (∫ x, S.room_error b (chunk n x) ∂p.μ) ≤
      |b - n * Trip.chi p S.ρ| + ∫ x, S.deviation p n (chunk n x) ∂p.μ := by
  have a := d.deviation_integrable n
  have i := integrable_const (μ := p.μ) |b - n * Trip.chi p S.ρ|
  have e := integral_add i a
  rw [integral_const,probReal_univ,one_smul] at e
  apply le_trans _ e.le
  refine integral_mono (d.room_integrable n b) (i.add a) fun x => ?_
  change max (b + Real.log (Trip.factor S.ρ (chunk n x))) 0 ≤
    |b - n * Trip.chi p S.ρ| + |n * Trip.chi p S.ρ + Real.log (Trip.factor S.ρ (chunk n x))|
  refine max_le ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
  exact le_trans (by ring_nf; exact le_rfl) (add_le_add (le_abs_self _) (le_abs_self _))

omit [Nonempty A] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem room_limit :
    Tendsto (fun b => (∫ x, S.room_error b (chunk (S.time p b) x) ∂p.μ) / b)
      atTop (𝓝 0) := by
  have δ := d.reparameterize d.deviation_limit
  have l := (((tendsto_const_nhds (x := (1:ℝ))).sub
    (d.time_rate.mul_const (Trip.chi p S.ρ))).abs).add δ
  rw [inv_mul_cancel₀ d.positive_chi.ne',sub_self,abs_zero,zero_mul,add_zero] at l
  apply squeeze_zero' _ _ l
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    exact div_nonneg (integral_nonneg fun _ => le_max_right _ _) hb.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  have u := div_le_div_of_nonneg_right (d.room_le (S.time p b) b) hb.le
  rw [add_div,show ∀ x : ℝ, |x| / b = |x / b| by intro x; rw [abs_div,abs_of_pos hb],
    sub_div,div_self hb.ne',mul_div_right_comm] at u
  exact u

theorem window (v : S.stable p V) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ b : ℝ in atTop, ∀ u : ℝ, Mesh.H ((S.measure p).map (proj V)) (u+b) -
      Mesh.H ((S.measure p).map (proj V)) u ≤ (S.D p V + ε) * b := by
  have i := d.reparameterize (d.mutual_rate v)
  rw [mul_comm (Trip.chi p S.ρ),mul_assoc,mul_inv_cancel₀ d.positive_chi.ne',mul_one] at i
  have o := (tendsto_const_nhds (x := Mesh.overhead E (Mesh.width E))).div_atTop
    (tendsto_id (x := atTop))
  have l := (i.add o).add (d.room_limit.const_mul (Module.finrank ℝ E : ℝ))
  rw [mul_zero,add_zero,add_zero] at l
  filter_upwards [eventually_gt_atTop (0:ℝ),l.eventually
    (gt_mem_nhds (lt_add_of_pos_right (S.D p V) e))] with b hb h u
  apply (d.window_price v u b (S.time p b)).trans
  apply (div_le_iff₀ hb).mp
  rw [add_div,add_div,mul_div_assoc]
  exact le_of_lt h

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Original length of a stationary block. Integrability is needed
only for a single letter. Counts recover the exact similarity ratio. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {N : ℕ}
open Report

namespace WordCode

variable (c : WordCode p S N)

def serial (w : List A) := w.flatMap c.word

def count (w : List A) (i : Fin N) := (c.serial w).count i

theorem serial_ratio (w : List A) : Trip.factor S.ρ w = Trip.factor c.ratio (c.serial w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change S.ρ a * Trip.factor S.ρ w = _
    rw [c.product a,ih]
    simp only [Trip.factor,serial,List.flatMap_cons,List.map_append,List.prod_append]

theorem ratio_eq {w v : List A} (h : c.count w = c.count v) :
    Trip.factor S.ρ w = Trip.factor S.ρ v := by
  have a : List.Perm (c.serial w) (c.serial v) := List.perm_iff_count.mpr (congrFun h)
  rw [c.serial_ratio w,c.serial_ratio v]
  exact (a.map c.ratio).prod_eq

def cost (x : Path A) := ((c.word (x 0)).length : ℝ)

def mean := ∫ x, c.cost x ∂p.μ

theorem mean_nn : 0 ≤ c.mean := integral_nonneg fun _ => Nat.cast_nonneg _

variable [Countable A] [MeasurableSingletonClass A]

def size (n : ℕ) := (reading A n).post (fun w => (c.serial w).length)

theorem cost_m : Measurable c.cost := (letter A).measurable (fun a => ((c.word a).length:ℝ))

theorem length_sum (n : ℕ) (x : Path A) :
    (c.size n x : ℝ) = Drift.total (shift 1) c.cost n x := by
  change ((c.serial (chunk n x)).length : ℝ) = _
  induction n with
  | zero => simp [chunk,serial,Drift.total]
  | succ n ih =>
    rw [WordInfo.last,serial,List.flatMap_append,List.length_append,Nat.cast_add,
      show ((List.flatMap c.word (chunk n x)).length:ℝ) = _ from ih,Drift.total,Drift.total,
      Finset.sum_range_succ]
    simp [cost]

theorem length_integrable (n : ℕ) : Integrable (fun x => (c.size n x:ℝ)) p.μ := by
  simp only [length_sum]
  exact Drift.total_integrable p.erg.toMeasurePreserving c.moment n

theorem length_mean (n : ℕ) : (∫ x, (c.size n x:ℝ) ∂p.μ) = n * c.mean := by
  simp only [length_sum]
  by_cases h : n = 0
  · simp [h,Drift.total]
  have e := Average.average_integral p.erg.toMeasurePreserving c.cost_m
    c.moment n (Nat.pos_of_ne_zero h)
  unfold Average.avg at e
  rw [integral_div,div_eq_iff (Nat.cast_ne_zero.mpr h),mul_comm] at e
  exact e

theorem length_limit :
    Tendsto (fun n : ℕ => ∫ x, |(c.size n x:ℝ) / n - c.mean| ∂p.μ)
      atTop (𝓝 0) := by
  simp only [length_sum]
  exact Average.mean p.erg c.cost_m c.moment (fun _ => Nat.cast_nonneg _)

end WordCode

end CutOverlaps.History.Junction
end

/-! A geometric comparison law gives an explicit logarithmic cost
for a nonnegative integer report of known first moment. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Junction

variable {Ω I J K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
namespace Report

variable [IsProbabilityMeasure μ] {L : Report Ω ℕ}

theorem length_bound (i : Integrable (fun x => (L x:ℝ)) μ) (n : ℕ) :
    FiniteCost μ L ∧ H μ L * Real.log 2 ≤
      Real.log (n+2) + (∫ x, (L x:ℝ) ∂μ) / (n+1) := by
  let r : ℝ := ((n:ℝ)+1) / (n+2)
  have a : 0 < (n:ℝ)+1 := by positivity
  have b : 0 < (n:ℝ)+2 := by positivity
  have rp : 0 < r := div_pos a b
  have rs : r < 1 := (div_lt_one b).mpr (by linarith)
  have p := sub_pos.mpr rs
  have m := (hasSum_geometric_of_lt_one rp.le rs).mul_left (1-r)
  rw [mul_inv_cancel₀ p.ne'] at m
  have e : 1 - r = ((n:ℝ)+2)⁻¹ := by unfold r; field_simp; ring
  have z : -Real.log r ≤ 1 / ((n:ℝ)+1) := by
    have l := Real.log_le_sub_one_of_pos (inv_pos.mpr rp)
    rw [Real.log_inv] at l
    apply l.trans
    unfold r
    rw [inv_div]
    field_simp
    linarith
  have it : Integrable (fun x => (Real.log ((n:ℝ)+2) + (L x:ℝ) * (-Real.log r)) / Real.log 2) μ :=
    ((integrable_const (Real.log ((n:ℝ)+2))).add
    (i.mul_const (-Real.log r))).div_const (Real.log 2)
  have q := predict (X := L) (μ := μ) (fun k => (mul_pos p (pow_pos rp k)).le) m it
    (ae_of_all _ fun x => by
      refine ⟨mul_pos p (pow_pos rp _),?_⟩
      unfold bits
      rw [Real.log_mul p.ne' (pow_pos rp _).ne',Real.log_pow,e,Real.log_inv]
      ring)
  obtain ⟨c,h⟩ := q
  rw [integral_div,integral_add (integrable_const _) (i.mul_const _),
    integral_const,probReal_univ,one_smul,integral_mul_const] at h
  refine ⟨c,((le_div_iff₀ log_two_pos).mp h).trans (add_le_add le_rfl ?_)⟩
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left z
    (show 0 ≤ ∫ x, (L x:ℝ) ∂μ from integral_nonneg fun _ => Nat.cast_nonneg _)

theorem log_of_count (n k : ℕ) :
    Real.log ((k:ℝ)+1) ≤ Real.log (n+2) + k / (n+1) := by
  have a : 0 < (n:ℝ)+1 := by positivity
  have b : 0 < (k:ℝ)+1 := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at h
  have d : ((k:ℝ)+1) / (n+1) - 1 ≤ k / (n+1) := by
    rw [add_div]
    have u : (1:ℝ) / (n+1) ≤ 1 := (div_le_one a).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  linarith only [h,d,Real.log_le_log a (show (n:ℝ)+1 ≤ n+2 by linarith)]

end Report

end CutOverlaps.History.Junction
end

/-! The scalar is recovered from counts in the original finite
alphabet. Even after recording total length, their joint cost
is logarithmic in the number of grouped letters. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {N : ℕ}
open Report

namespace WordCode

variable (c : WordCode p S N)

variable [Countable A] [MeasurableSingletonClass A]

def counter (n : ℕ) := (reading A n).post c.count

def cap (n : ℕ) := Real.log ((n:ℝ)+2) + c.mean

theorem length_price (n : ℕ) :
    FiniteCost p.μ (c.size n) ∧ H p.μ (c.size n) * Real.log 2 ≤ c.cap n := by
  obtain ⟨i,h⟩ := length_bound (c.length_integrable n) n
  rw [c.length_mean n] at h
  refine ⟨i,h.trans (add_le_add le_rfl ?_)⟩
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr
  nlinarith [c.mean_nn]

def menus (N k : ℕ) := Fintype.piFinset (fun _ : Fin N => Finset.range (k+1))

theorem counter_price (n : ℕ) :
    FiniteCost p.μ ((c.size n).pair (c.counter n)) ∧
    H p.μ ((c.size n).pair (c.counter n)) * Real.log 2 ≤ (N+1) * c.cap n := by
  let g := fun x => Real.log ((n:ℝ)+2) + (c.size n x:ℝ) / (n+1)
  have l := c.length_price n
  have i : Integrable g p.μ :=
    (integrable_const _).add ((c.length_integrable n).div_const _)
  have b (k : ℕ) : (menus N k).Nonempty :=
    ⟨fun _ => 0,Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have u : ∀ᵐ x ∂p.μ, c.counter n x ∈ menus N (c.size n x) :=
    ae_of_all _ fun x => Fintype.mem_piFinset.mpr fun a => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (List.count_le_length (a := a) (l := c.serial (chunk n x))))
  have le : ∀ᵐ x ∂p.μ, Real.log (menus N (c.size n x)).card / Real.log 2 ≤
      N * g x / Real.log 2 := by
    filter_upwards with x
    have card (k : ℕ) : (menus N k).card = (k+1)^N := by
      simp [menus,Fintype.card_piFinset]
    rw [card,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Real.log_pow]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (log_of_count n _) (Nat.cast_nonneg _)) log_two_pos.le
  obtain ⟨a,h⟩ := from_menu l.1 b u ((i.const_mul (N:ℝ)).div_const _) le
  rw [integral_div,integral_const_mul] at h
  have ig : (∫ x, g x ∂p.μ) ≤ c.cap n := by
    unfold g
    rw [integral_add (integrable_const _) ((c.length_integrable n).div_const _),
      integral_const,probReal_univ,one_smul,integral_div,c.length_mean]
    refine add_le_add le_rfl ((div_le_iff₀ (by positivity : (0:ℝ) < n+1)).mpr ?_)
    nlinarith [c.mean_nn]
  refine ⟨a,(mul_le_mul_of_nonneg_right h log_two_pos.le).trans ?_⟩
  rw [add_mul,div_mul_cancel₀ _ log_two_pos.ne',add_mul,one_mul,add_comm _ (c.cap n)]
  exact add_le_add l.2 (mul_le_mul_of_nonneg_left ig (Nat.cast_nonneg _))

end WordCode

end CutOverlaps.History.Junction
end

/-! The exact scalar report, logarithmic price and vanishing rate.
We use representatives in the countable set of finite words. -/

noncomputable section
open MeasureTheory Set Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A} {s t : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    {S : Similarities A E} {N : ℕ}
open Report

namespace Similarities

variable (S : Similarities A E)

def scalar (w : List A) := (Quotient.mk (Setoid.ker (Trip.factor S.ρ)) w).out

theorem scalar_value (w : List A) :
    Trip.factor S.ρ (S.scalar w) = Trip.factor S.ρ w :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (Setoid.ker (Trip.factor S.ρ)) w))

theorem scalar_iff (u v : List A) :
    S.scalar u = S.scalar v ↔ Trip.factor S.ρ u = Trip.factor S.ρ v := by
  constructor
  · intro h
    rw [←S.scalar_value u,h,S.scalar_value]
  exact fun h => congrArg Quotient.out (Quotient.sound (s := Setoid.ker (Trip.factor S.ρ)) h)

variable [Countable A] [MeasurableSingletonClass A]

def scaleLabel (n : ℕ) := (reading A n).post S.scalar

def scaleCost (p : Law A) (n : ℕ) := H p.μ (S.scaleLabel n) * Real.log 2

end Similarities

namespace WordCode
variable [Countable A] [MeasurableSingletonClass A] (c : WordCode p S N)

theorem scalar_price (n : ℕ) : FiniteCost p.μ (S.scaleLabel n) ∧
    S.scaleCost p n ≤ (N+1) * c.cap n := by
  obtain ⟨i,h⟩ := c.counter_price n
  have b := finer (Y := S.scaleLabel n) i (ae_of_all _ fun x => ae_of_all _ fun y e =>
    (S.scalar_iff (chunk n y) (chunk n x)).mpr (c.ratio_eq
      (congrArg Prod.snd e)))
  exact ⟨b.1,(mul_le_mul_of_nonneg_right b.2 log_two_pos.le).trans h⟩

omit [Countable A] [MeasurableSingletonClass A] in
theorem cap_limit : Tendsto (fun n : ℕ => c.cap n / n) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_two) tendsto_natCast_atTop_atTop
  have a := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t
  have l := (a.div (tendsto_natCast_div_add_atTop (2:ℝ)) one_ne_zero).add
    ((tendsto_const_nhds (x := c.mean)).div_atTop tendsto_natCast_atTop_atTop)
  rw [zero_div,add_zero] at l
  apply l.congr'
  filter_upwards with n
  change Real.log ((n:ℝ)+2) / ((n:ℝ)+2) / (n / ((n:ℝ)+2)) + c.mean / n = _
  rw [div_div_div_cancel_right₀ (by positivity : (n:ℝ)+2 ≠ 0),←add_div]
  rfl

end WordCode

namespace IntegrableWords
variable [Countable A] [MeasurableSingletonClass A] (d : IntegrableWords p S)
include d

theorem scalar_finite (n : ℕ) : FiniteCost p.μ (S.scaleLabel n) := by
  obtain ⟨N,_,⟨c⟩⟩ := d.raw
  exact (c.scalar_price n).1

theorem scalar_limit : Tendsto (fun n : ℕ => S.scaleCost p n / n) atTop (𝓝 0) := by
  obtain ⟨N,_,⟨c⟩⟩ := d.raw
  have l := c.cap_limit.const_mul ((N:ℝ)+1)
  rw [mul_zero] at l
  refine squeeze_zero (fun n => div_nonneg
    (mul_nonneg (integral_nonneg fun _ => bits_nn p.μ (S.scaleLabel n) _)
      log_two_pos.le) (Nat.cast_nonneg _)) (fun n => ?_) l
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (c.scalar_price n).2 (Nat.cast_nonneg _)

end IntegrableWords

end CutOverlaps.History.Junction
end

/-! Two deterministic changes of scale for arbitrary points and a
positive ratio. The same bounds work under any conditioning. -/

noncomputable section
open MeasureTheory Set Filter Topology Module
open scoped Classical ENNReal InnerProductSpace
namespace CutOverlaps.History.Junction
namespace Mesh

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable {x y : E} {r R : ℝ}

theorem point_of_offset (rp : 0 < r) (h : 0 ≤ R) (e : dist x (r • y) ≤ r * R)
    (t : ℝ) :
    dist x (r • center 0 (key 0 y)) ≤
      (R+width E) * Real.exp |t + Real.log r| * Real.exp (-t) := by
  have c := close 0 y
  rw [neg_zero,Real.exp_zero,mul_one] at c
  have a : r ≤ Real.exp |t + Real.log r| * Real.exp (-t) := by
    rw [←Real.exp_add,←Real.log_le_log_iff rp (Real.exp_pos _),Real.log_exp]
    linarith [le_abs_self (t + Real.log r)]
  refine (dist_triangle x (r • y) _).trans ?_
  rw [dist_smul₀,Real.norm_of_nonneg rp.le,mul_assoc (R+width E)]
  apply (add_le_add e (mul_le_mul_of_nonneg_left c rp.le)).trans
  rw [←mul_add,mul_comm r]
  exact mul_le_mul_of_nonneg_left a (add_nonneg h (width_pos E).le)

theorem offset_of_point (rp : 0 < r) (h : 0 ≤ R) (e : dist x (r • y) ≤ r * R)
    (t : ℝ) :
    dist y (r⁻¹ • center t (key t x)) ≤
      (R+width E) * Real.exp |t + Real.log r| * Real.exp (-0) := by
  have a : r⁻¹ * Real.exp (-t) ≤ Real.exp |t + Real.log r| := by
    rw [←Real.exp_log (inv_pos.mpr rp),←Real.exp_add,Real.log_inv,Real.exp_le_exp]
    linarith [neg_le_abs (t + Real.log r)]
  have b := Real.one_le_exp_iff.mpr (abs_nonneg (t + Real.log r))
  have c : dist y (r⁻¹ • x) ≤ R := by
    conv_lhs => lhs; rw [←inv_smul_smul₀ rp.ne' y]
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr rp).le,dist_comm]
    exact (mul_le_mul_of_nonneg_left e (inv_pos.mpr rp).le).trans_eq
      (inv_mul_cancel_left₀ rp.ne' _)
  refine (dist_triangle y (r⁻¹ • x) _).trans ?_
  rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr rp).le,neg_zero,Real.exp_zero,mul_one,add_mul]
  refine add_le_add (c.trans (le_mul_of_one_le_right h b))
    ((mul_le_mul_of_nonneg_left (close t x) (inv_pos.mpr rp).le).trans ?_)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (width_pos E).le

end Mesh

end CutOverlaps.History.Junction
end

/-! The natural label, including the exact ratio. The projected
translation is read in ambient coordinates. No invariance condition
on the kernel is needed for the deterministic comparisons. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

open Mesh Report
variable [Countable A] [MeasurableSingletonClass A]

def offset (S : Similarities A E) (V : Submodule ℝ E) (w : List A) :=
  (Trip.factor S.ρ w)⁻¹ • proj V (points S.f w 0)

omit [Countable A] [MeasurableSingletonClass A] [BorelSpace E] in
theorem offset_error {R : ℝ} (h : ∀ x, ‖S.Y x‖ ≤ R)
    (V : Submodule ℝ E) (n : ℕ) (x : Path A) :
    dist (S.project V x) (Trip.factor S.ρ (chunk n x) • S.offset V (chunk n x)) ≤
      Trip.factor S.ρ (chunk n x) * R := by
  rw [offset,smul_inv_smul₀ (Trip.factor_pos S.pos _).ne',project,S.code.iterate x n,
    dist_eq_norm,←map_sub]
  apply (projection_bound _ _).trans
  rw [←dist_eq_norm,S.multiply,dist_zero_right]
  exact mul_le_mul_of_nonneg_left (h _) (Trip.factor_pos S.pos _).le

def mark (S : Similarities A E) (V : Submodule ℝ E) (n : ℕ) (x : Path A) :=
  S.offset V (chunk n x)

omit [BorelSpace E] in
theorem mark_m (S : Similarities A E) (V : Submodule ℝ E) (n : ℕ) :
    Measurable (S.mark V n) := (reading A n).measurable (S.offset V)

def label (S : Similarities A E) (V : Submodule ℝ E) (n : ℕ) :=
  (S.scaleLabel n).pair (Mesh.read (S.mark_m V n) 0)

def label_cost (S : Similarities A E) (ν : Measure (Path A)) (V : Submodule ℝ E) (n : ℕ) :=
  Report.H ν (S.label V n) * Real.log 2

theorem label_eq (S : Similarities A E) (V : Submodule ℝ E) (n : ℕ) (x y : Path A) :
    S.label V n x = S.label V n y ↔
      Trip.factor S.ρ (chunk n x) = Trip.factor S.ρ (chunk n y) ∧
      Mesh.key 0 (S.offset V (chunk n x)) = Mesh.key 0 (S.offset V (chunk n y)) := by
  exact (Prod.mk.injEq _ _ _ _).to_iff.trans
    (and_congr_left' (S.scalar_iff (chunk n x) (chunk n y)))

theorem label_finite {n : ℕ} {ν : Measure (Path A)} [IsProbabilityMeasure ν]
    (i : FiniteCost ν (reading A n)) (V : Submodule ℝ E) : FiniteCost ν (S.label V n) :=
  (finer (Y := S.label V n) i (ae_of_all _ fun _ => ae_of_all _ fun _ e =>
    congrArg (fun w => (S.scalar w,Mesh.key 0 (S.offset V w))) e)).1

def precision (S : Similarities A E) (p : Law A) (n : ℕ) := n * Trip.chi p S.ρ

def fee (S : Similarities A E) (p : Law A) (ν : Measure (Path A)) (R : ℝ) (n : ℕ) :=
  Mesh.overhead E (R+Mesh.width E) +
    Module.finrank ℝ E * ∫ x, S.deviation p n (chunk n x) ∂ν

omit [BorelSpace E] [Countable A] [MeasurableSingletonClass A] [FiniteDimensional ℝ E] in
theorem scalar_error (S : Similarities A E) (p : Law A) (n : ℕ) (w : List A) :
    S.deviation p n (S.scalar w) = S.deviation p n w := by
  rw [Similarities.deviation,S.scalar_value,Similarities.deviation]

end Similarities

end CutOverlaps.History.Junction
end

/-! From the exact scalar and one projected label to the projected
grid. This direction works simultaneously for all kernels and for
every posterior law with the two indicated first moments. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

open Mesh Report
variable [Countable A] [MeasurableSingletonClass A]

variable {ν : Measure (Path A)} [IsProbabilityMeasure ν] {R : ℝ} {n : ℕ}

theorem grid_of_label (r : 0 ≤ R) (h : ∀ x, ‖S.Y x‖ ≤ R)
    (ci : FiniteCost ν (reading A n))
    (i : Integrable (fun x => S.deviation p n (chunk n x)) ν) (V : Submodule ℝ E) :
    Report.H ν (Mesh.read (S.project_m V) (S.precision p n)) * Real.log 2 ≤
      S.label_cost ν V n + S.fee p ν R n := by
  let X := S.label V n
  let P := fun z : List A × Mesh.Index E => Trip.factor S.ρ z.1 • Mesh.center 0 z.2
  let G := fun z : List A × Mesh.Index E => S.deviation p n z.1
  have e : (fun x => G (X x)) = (fun x => S.deviation p n (chunk n x)) := by
    funext x
    exact S.scalar_error p n _
  have ig : Integrable (fun x => G (X x)) ν := e.symm ▸ i
  have a : ∀ᵐ x ∂ν, dist (S.project V x) (P (X x)) ≤
      (R+Mesh.width E) * Real.exp (G (X x)) * Real.exp (-(S.precision p n)) := by
    filter_upwards with x
    rw [show G (X x) = _ from congrFun e x]
    change dist (S.project V x) (Trip.factor S.ρ (S.scalar (chunk n x)) •
      Mesh.center 0 (Mesh.key 0 (S.offset V (chunk n x)))) ≤ _
    rw [S.scalar_value]
    exact Mesh.point_of_offset (Trip.factor_pos S.pos _) r (offset_error h V n x)
      (S.precision p n)
  have q := (Mesh.predicted (S.project_m V) (add_nonneg r (Mesh.width_pos E).le)
    (label_finite (S := S) ci V) P G (fun _ => abs_nonneg _) ig a).2
  change Report.H ν _ * Real.log 2 ≤ S.label_cost ν V n +
    (_ + (Module.finrank ℝ E:ℝ) * ∫ x, G (X x) ∂ν) at q
  rw [e] at q
  exact q

theorem map_of_label (r : 0 ≤ R) (h : ∀ x, ‖S.Y x‖ ≤ R)
    (ci : FiniteCost ν (reading A n))
    (i : Integrable (fun x => S.deviation p n (chunk n x)) ν) (V : Submodule ℝ E) :
    Mesh.H ((ν.map S.Y).map (proj V)) (S.precision p n) ≤
      S.label_cost ν V n + S.fee p ν R n := by
  have f : MeasurePreserving (S.project V) ν ((ν.map S.Y).map (proj V)) :=
    ⟨S.project_m _,(Measure.map_map (proj V).continuous.measurable S.measurable).symm⟩
  have g := grid_of_label r h ci i V
  rw [Mesh.H,←Report.h_pull f]
  exact g

end Similarities

end CutOverlaps.History.Junction
end

/-! Recovering the natural label from a mesh and the exact scalar
costs only the expected scale deviation and a fixed constant. -/

noncomputable section
open MeasureTheory Set Filter Topology ProbabilityTheory MobiusOverlaps.Cuts
open scoped Classical ENNReal ProbabilityTheory InnerProductSpace
namespace CutOverlaps.History.Junction

variable {A : Type*} [MeasurableSpace A] {p : Law A}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace Similarities

variable [MeasurableSpace E] [BorelSpace E] {S : Similarities A E} {V W : Submodule ℝ E}

open Mesh Report
variable [Countable A] [MeasurableSingletonClass A]

variable {ν : Measure (Path A)} [IsProbabilityMeasure ν] {R : ℝ} {n : ℕ}

theorem label_of_grid (r : 0 ≤ R) (h : ∀ x, ‖S.Y x‖ ≤ R)
    (cs : FiniteCost ν (S.scaleLabel n))
    (cg : FiniteCost ν (Mesh.read (S.project_m V) (S.precision p n)))
    (i : Integrable (fun x => S.deviation p n (chunk n x)) ν) :
    S.label_cost ν V n ≤ Report.H ν (S.scaleLabel n) * Real.log 2 +
      Report.H ν (Mesh.read (S.project_m V) (S.precision p n)) * Real.log 2 +
      S.fee p ν R n := by
  let t := S.precision p n
  let X := (S.scaleLabel n).pair (Mesh.read (S.project_m V) t)
  let P := fun z : List A × Mesh.Index E => (Trip.factor S.ρ z.1)⁻¹ • Mesh.center t z.2
  let G := fun z : List A × Mesh.Index E => S.deviation p n z.1
  have e : (fun x => G (X x)) = (fun x => S.deviation p n (chunk n x)) := by
    funext x
    exact S.scalar_error p n _
  have ig : Integrable (fun x => G (X x)) ν := e.symm ▸ i
  have a : ∀ᵐ x ∂ν, dist (S.mark V n x) (P (X x)) ≤
      (R+Mesh.width E) * Real.exp (G (X x)) * Real.exp (-0) := by
    filter_upwards with x
    rw [show G (X x) = _ from congrFun e x]
    change dist _ ((Trip.factor S.ρ (S.scalar (chunk n x)))⁻¹ •
      Mesh.center t (Mesh.key t (S.project V x))) ≤ _
    rw [S.scalar_value]
    exact Mesh.offset_of_point (Trip.factor_pos S.pos _) r (offset_error h V n x) t
  have b := combined cs cg
  have q := Mesh.error_price (S.mark_m V n) (add_nonneg r (Mesh.width_pos E).le)
    b.1 P G (fun _ => abs_nonneg _) ig a
  have f := finer (Y := S.label V n) q.1 (ae_of_all _ fun _ => ae_of_all _ fun _ z =>
    congrArg (fun w => (w.1.1,w.2)) z)
  have u := (mul_le_mul_of_nonneg_right f.2 log_two_pos.le).trans q.2
  change S.label_cost ν V n ≤ Report.H ν X * Real.log 2 +
    (_ + (Module.finrank ℝ E:ℝ) * ∫ x, G (X x) ∂ν) at u
  rw [e] at u
  rw [←add_mul]
  exact u.trans (add_le_add (mul_le_mul_of_nonneg_right b.2 log_two_pos.le) le_rfl)

end Similarities

end CutOverlaps.History.Junction
end
