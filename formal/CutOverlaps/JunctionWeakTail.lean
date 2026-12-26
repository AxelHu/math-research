import CutOverlaps.JunctionRoots
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Only the nonnegative half-line of a finite Young function is used. The pointwise ε-quadratic estimate also applies to all fixed real powers in [1,2). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

structure Young (Φ : ℝ → ℝ) : Prop where
  zero : Φ 0 = 0
  nonnegative : ∀ x ≥ 0, 0 ≤ Φ x
  convex : ConvexOn ℝ (Ici 0) Φ
  small : Tendsto (fun x => Φ x / x^2) atTop (𝓝 0)

namespace Young
variable {Φ : ℝ → ℝ} (h : Young Φ)

include h

theorem segment {x y : ℝ} (hx : 0 ≤ x) (xy : x ≤ y) (hy : 0 < y) :
    Φ x ≤ x/y * Φ y := by
  have v := h.convex.2 (mem_Ici.mpr hy.le) (mem_Ici.mpr le_rfl)
    (div_nonneg hx hy.le) (sub_nonneg.mpr ((div_le_one hy).mpr xy))
    (by ring : x/y + (1-x/y) = 1)
  simpa only [smul_eq_mul,mul_zero,h.zero,add_zero,div_mul_cancel₀ _ hy.ne'] using v

theorem monotone : MonotoneOn Φ (Ici 0) := by
  intro x hx y hy xy
  rcases (mem_Ici.mp hy).eq_or_lt with z | pos
  · exact le_of_eq (congrArg Φ (le_antisymm xy (z.symm.trans_le hx)))
  exact (h.segment hx xy pos).trans (mul_le_of_le_one_left (h.nonnegative _ pos.le)
    ((div_le_one pos).mpr xy))

theorem gentle : Gentle Φ := by
  intro ε he
  obtain ⟨y,hy⟩ := (eventually_atTop.1 ((h.small.eventually (ge_mem_nhds zero_lt_one)).and
    (eventually_ge_atTop 1)))
  have yp := zero_lt_one.trans_le (hy y le_rfl).2
  let b := Φ y/y
  refine ⟨1+b^2/(4*ε),by positivity,?_⟩
  intro x hx
  rcases le_total y x with le | le
  · have hi : Φ x ≤ x^2 := (div_le_one (sq_pos_of_pos (yp.trans_le le))).mp (hy x le).1
    exact hi.trans (le_add_of_nonneg_of_le he.le (le_mul_of_one_le_left (sq_nonneg _)
      (le_add_of_nonneg_right (by positivity))))
  have hi : Φ x ≤ b*x := (h.segment hx le yp).trans_eq (by dsimp [b];ring)
  have arg : b*x ≤ ε + b^2/(4*ε)*x^2 := by
    field_simp
    nlinarith only [sq_nonneg (2*ε-b*x)]
  rw [add_mul,one_mul,←add_assoc]
  exact hi.trans (arg.trans (add_le_add_left (le_add_of_nonneg_right (sq_nonneg _)) _))

theorem rescale {c : ℝ} (hc : 0 < c) : Gentle (fun x => Φ (x/c)) := by
  intro ε he
  obtain ⟨C,pos,ok⟩ := h.gentle ε he
  refine ⟨C/c^2,by positivity,fun x hx => (ok (x/c) (div_nonneg hx hc.le)).trans_eq ?_⟩
  rw [div_pow]
  ring

theorem rescale_mono {c : ℝ} (hc : 0 < c) : MonotoneOn (fun x => Φ (x/c)) (Ici 0) :=
  fun _ hx _ hy le => h.monotone (div_nonneg hx hc.le) (div_nonneg hy hc.le)
    (div_le_div_of_nonneg_right le hc.le)

omit h in
theorem power {u : ℝ} (lo : 1 ≤ u) (hi : u < 2) : Young (fun x => x^u) where
  zero := Real.zero_rpow (zero_lt_one.trans_le lo).ne'
  nonnegative _ hx := Real.rpow_nonneg hx _
  convex := convexOn_rpow lo
  small := by
    apply (tendsto_rpow_neg_atTop (sub_pos.mpr hi)).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [neg_sub,Real.rpow_sub hx,Real.rpow_two]

end Young

end CutOverlaps.History.Tail
end

/-! Two diagonal summability tests suffice simultaneously for all fixed subcritical powers and all scales of one prescribed Young function. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def powerIndex (n : ℕ) := 2 - 1 / (n + 1 : ℝ)
def zoom (n : ℕ) : ℝ := n + 1

theorem power_lt (n : ℕ) : powerIndex n < 2 :=
  sub_lt_self _ (by positivity)

theorem power_ge (n : ℕ) : 1 ≤ powerIndex n := by
  have h : 1 / (n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
  unfold powerIndex
  linarith

theorem power_limit : Tendsto powerIndex atTop (𝓝 2) := by
  simpa only [sub_zero] using tendsto_const_nhds (x := (2:ℝ)) |>.sub
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem zoom_limit : Tendsto zoom atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

namespace Levels
variable {m : Mixture X Y ℕ} (r : Levels m)

theorem one_height (j : ℕ) : 1 ≤ r.height j :=
  (one_le_div (m.positive _)).mpr ((r.mass j).trans ((by norm_num : (1:ℝ)/4 ≤ 1).trans (r.large j)))

theorem tariff_le {ψ ψ' : ℝ → ℝ} (h : ∀ x ≥ 1, ψ x ≤ ψ' x) :
    r.tariff ψ ≤ r.tariff ψ' :=
  ENNReal.tsum_le_tsum fun j => mul_le_mul_right
    (ENNReal.ofReal_le_ofReal (h _ (r.one_height j))) _

end Levels

namespace Levels

variable {m : ℕ → Mixture X Y ℕ} (r : ∀ n, Levels (m n))

theorem power_average (low : Tendsto (fun n => (r n).budget) atTop (𝓝 0))
    (pay : Tendsto (fun n => (r n).tariff (fun x => x ^ powerIndex n)) atTop (𝓝 0))
    {u : ℝ} (lo : 1 ≤ u) (hi : u < 2) :
    Tendsto (fun n => average (m n).q (m n).h (fun x => x^u)) atTop (𝓝 0) := by
  have h := Young.power lo hi
  apply average_zero r low h.monotone h.gentle
  refine tendsto_nhds_bot_mono pay ?_
  filter_upwards [power_limit.eventually_const_le hi] with n hn
  exact (r n).tariff_le (fun _ hx => Real.rpow_le_rpow_of_exponent_le hx hn)

theorem modular_zero (low : Tendsto (fun n => (r n).budget) atTop (𝓝 0))
    {Φ : ℝ → ℝ} (h : Young Φ)
    (pay : Tendsto (fun n => (r n).tariff (fun x => Φ (zoom n * x))) atTop (𝓝 0))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => average (m n).q (m n).h (fun x => Φ (x/ε))) atTop (𝓝 0) := by
  apply average_zero r low (h.rescale_mono he) (h.rescale he)
  refine tendsto_nhds_bot_mono pay ?_
  filter_upwards [zoom_limit.eventually (eventually_ge_atTop ε⁻¹)] with n hn
  refine (r n).tariff_le (fun x hx => h.monotone ?_ ?_ ?_)
  · exact div_nonneg (zero_le_one.trans hx) he.le
  · exact mul_nonneg ((inv_pos.mpr he).le.trans hn) (zero_le_one.trans hx)
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right hn (zero_le_one.trans hx)

end Levels

end CutOverlaps.History.Tail
end

/-! Telescoping two consecutive square-root increments brackets the normalizing sum on both sides with absolute error at most two. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Digit
open Finset

def term (i : ℕ) : ℝ := 1 / √(i+1:ℝ)
def total (N : ℕ) := ∑ i ∈ range N, term i
def c (N : ℕ) := √(N:ℝ) / total N

theorem step (x : ℝ) (hx : 0 ≤ x) :
    (√(x+1) - √x) * (√(x+1) + √x) = 1 := by
  rw [mul_comm,←sq_sub_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt hx]
  ring

theorem term_bounds (i : ℕ) :
    √(i+1:ℝ) - √(i:ℝ) ≤ term i ∧
    term i ≤ 2 * (√(i+1:ℝ) - √(i:ℝ)) ∧
    2 * (√(i+1+1:ℝ) - √(i+1:ℝ)) ≤ term i := by
  have p : 0 < √(i+1:ℝ) := by positivity
  have a : √(i:ℝ) ≤ √(i+1:ℝ) := Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have b : √(i+1:ℝ) ≤ √(i+1+1:ℝ) := Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one)
  have ab := step i (Nat.cast_nonneg i)
  have bc := step (i+1) (by positivity)
  unfold term
  refine ⟨(le_div_iff₀ p).mpr ?_,(div_le_iff₀ p).mpr ?_,(le_div_iff₀ p).mpr ?_⟩
  · nlinarith only [ab,mul_nonneg (sub_nonneg.mpr a) (Real.sqrt_nonneg (i:ℝ))]
  · nlinarith only [ab,sq_nonneg (√(i+1:ℝ) - √(i:ℝ))]
  · nlinarith only [bc,sq_nonneg (√(i+1+1:ℝ) - √(i+1:ℝ))]

theorem total_bounds (N : ℕ) :
    √(N:ℝ) ≤ total N ∧ total N ≤ 2*√(N:ℝ) ∧ 2*√(N:ℝ) - 2 ≤ total N := by
  constructor
  · have h : ∑ i ∈ range N, (√(↑(i+1):ℝ) - √(i:ℝ)) ≤ total N := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (sum_le_sum (s := range N) (fun i _ => (term_bounds i).1))
    rw [sum_range_sub (fun i => √(i:ℝ))] at h
    simpa only [Nat.cast_zero,Real.sqrt_zero,sub_zero] using h
  constructor
  · have h : total N ≤ ∑ i ∈ range N, 2 * (√(↑(i+1):ℝ) - √(i:ℝ)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using
        (sum_le_sum (s := range N) (fun i _ => (term_bounds i).2.1))
    rw [←mul_sum,sum_range_sub (fun i => √(i:ℝ))] at h
    simpa only [Nat.cast_zero,Real.sqrt_zero,sub_zero] using h
  have h : ∑ i ∈ range N, 2 * (√(↑(i+1)+1:ℝ) - √(i+1:ℝ)) ≤ total N := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      (sum_le_sum (s := range N) (fun i _ => (term_bounds i).2.2))
  rw [←mul_sum,sum_range_sub (fun i => √(i+1:ℝ))] at h
  simp only [Nat.cast_zero,zero_add,Real.sqrt_one] at h
  linarith only [h,Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one : (N:ℝ) ≤ N+1)]

end Digit

end CutOverlaps.History.Tail
end

/-! Conclusions in the native extended-real Lp norm and the Luxemburg infimum over positive real scales, with value ∞ when no scale qualifies. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

def lux (Φ : ℝ → ℝ) (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ⨅ ε : ℝ, ⨅ (_ : 0 < ε), ⨅ (_ : ∫⁻ x, ENNReal.ofReal (Φ (|f x|/ε)) ∂μ ≤ 1),
    ENNReal.ofReal ε

theorem lux_le {Φ : ℝ → ℝ} {μ : Measure X} {f : X → ℝ} {ε : ℝ} (he : 0 < ε)
    (h : average μ f (fun x => Φ (x/ε)) ≤ 1) :
    lux Φ μ (fun x => f x - 1) ≤ ENNReal.ofReal ε :=
  iInf_le_of_le ε (iInf_le_of_le he (iInf_le_of_le h le_rfl))

theorem norm_eq (μ : Measure X) (f : X → ℝ) {u : ℝ} (hu : 0 < u) :
    eLpNorm (fun x => f x - 1) (ENNReal.ofReal u) μ =
      average μ f (fun t => t^u) ^ (1/u) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hu.le]
  simp only [Real.enorm_eq_ofReal_abs,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hu.le]
  rfl

namespace Levels

variable {m : ℕ → Mixture X Y ℕ} (r : ∀ n, Levels (m n))

theorem norm_zero (low : Tendsto (fun n => (r n).budget) atTop (𝓝 0))
    (pay : Tendsto (fun n => (r n).tariff (fun x => x ^ powerIndex n)) atTop (𝓝 0))
    {u : ℝ} (lo : 1 ≤ u) (hi : u < 2) :
    Tendsto (fun n => eLpNorm (fun z => (m n).h z - 1) (ENNReal.ofReal u) (m n).q)
      atTop (𝓝 0) := by
  have pos := zero_lt_one.trans_le lo
  have e := (ENNReal.continuous_rpow_const (y := 1/u)).continuousAt.tendsto.comp
    (power_average r low pay lo hi)
  simp only [Function.comp_def,ENNReal.zero_rpow_of_pos (one_div_pos.mpr pos)] at e
  simpa only [norm_eq _ _ pos] using e

theorem lux_zero (low : Tendsto (fun n => (r n).budget) atTop (𝓝 0))
    {Φ : ℝ → ℝ} (h : Young Φ)
    (pay : Tendsto (fun n => (r n).tariff (fun x => Φ (zoom n * x))) atTop (𝓝 0)) :
    Tendsto (fun n => lux Φ (m n).q (fun z => (m n).h z - 1)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  by_cases top : ε = ∞
  · exact Eventually.of_forall (fun _ => le_top.trans_eq top.symm)
  have p := ENNReal.toReal_pos he.ne' top
  filter_upwards [(modular_zero r low h pay p).eventually (ge_mem_nhds zero_lt_one)] with n hn
  exact (lux_le p hn).trans_eq (ENNReal.ofReal_toReal top)

end Levels

end CutOverlaps.History.Tail
end

/-! The density of a cyclic difference at an independent uniform rank, indexed from zero. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Digit
open Finset

theorem total_pos {N : ℕ} (h : 0 < N) : 0 < total N :=
  (by positivity : 0 < √(N:ℝ)).trans_le (total_bounds N).1

theorem ratio {N : ℕ} (h : 0 < N) : 1/2 ≤ c N ∧ c N ≤ 1 ∧
    c N ≤ 1/2 + 1/√(N:ℝ) := by
  have p := total_pos h
  obtain ⟨a,b,d⟩ := total_bounds N
  unfold c
  refine ⟨(le_div_iff₀ p).mpr (by linarith),(div_le_one p).mpr a,?_⟩
  have e : (1:ℝ) / total N ≤ 1 / √(N:ℝ) := one_div_le_one_div_of_le (by positivity) a
  refine le_trans ?_ (add_le_add_right e (1/2))
  rw [div_le_iff₀ p,add_mul,div_mul_cancel₀ _ p.ne']
  linarith only [d]

theorem ratio_limit : Tendsto c atTop (𝓝 (1/2)) := by
  have t : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have u := (tendsto_const_nhds (x := (1:ℝ)/2)).add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop t)
  rw [add_zero] at u
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u
    ((eventually_gt_atTop 0).mono fun _ h => (ratio h).1)
    ((eventually_gt_atTop 0).mono fun _ h => (ratio h).2.2)

def rank {N : ℕ} (i : Fin N) := c N * √(N:ℝ) * term i.val

theorem limits {N : ℕ} (i : Fin N) : 1/2 ≤ rank i ∧ rank i ≤ √(N:ℝ) := by
  have h := Nat.zero_lt_of_lt i.isLt
  have p : 0 < √(i.val+1:ℝ) := by positivity
  have hi : √(i.val+1:ℝ) ≤ √(N:ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)
  have lo : 1 ≤ √(i.val+1:ℝ) := Real.one_le_sqrt.mpr (by simp)
  obtain ⟨a,b,_⟩ := ratio h
  rw [rank,term,←mul_div_assoc,mul_one]
  constructor
  · exact (le_div_iff₀ p).mpr (mul_le_mul a hi p.le ((by norm_num : (0:ℝ) ≤ 1/2).trans a))
  · rw [div_le_iff₀ p,mul_comm (c N)]
    exact mul_le_mul_of_nonneg_left (b.trans lo) (Real.sqrt_nonneg _)

theorem rank_total {N : ℕ} (h : 0 < N) : (∑ i : Fin N, rank i) = N := by
  unfold rank
  rw [←mul_sum,Fin.sum_univ_eq_sum_range term,←show total N = ∑ i ∈ range N, term i from rfl,c]
  field_simp [(total_pos h).ne']
  exact Real.sq_sqrt (Nat.cast_nonneg _)

theorem rank_square {N : ℕ} (i : Fin N) :
    rank i ^ 2 = c N ^ 2 * N / (i.val+1:ℝ) := by
  rw [rank,term,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_pow,one_pow,
    Real.sq_sqrt (by positivity),mul_one_div]

end Digit

end CutOverlaps.History.Tail
end

/-! Return every distributional conclusion to the native density on the two-sided stream, without regularity requirements on the test functions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts CommonStates.Process
variable {A : Type*} [MeasurableSpace A] [MeasurableSpace S]
namespace Mixture
variable (m : Mixture (Stream A) (Stream A) S)

omit [MeasurableSpace S] in
theorem cut_embedding : MeasurableEmbedding (cut (Λ := A) 0) := by
  let e : MobiusOverlaps.Cuts.Path A ≃ᵐ Stream A × Stream A :=
    ⟨⟨cut 0,sew,sew_cut,cut_sew⟩,m_cut 0,sew_m⟩
  exact e.measurableEmbedding

theorem profile_full (g : ℝ → ℝ) :
    profile (joint m.full 0) (g ∘ m.fullDensity) = profile m.q (g ∘ m.h) := by
  ext t
  rw [profile,profile,measureReal_def,measureReal_def,←m.independent_full,cut_embedding.map_apply]
  congr 2
  apply measure_congr
  filter_upwards [m.full_equiv] with x hx
  exact congrArg (fun a => t < g a) hx.symm

theorem weak_full : weak (joint m.full 0) (centered m.fullDensity) = weak m.q (centered m.h) := by
  have eq : profile (joint m.full 0) (centered m.fullDensity) = profile m.q (centered m.h) :=
    m.profile_full (fun x => |x-1|)
  unfold weak values
  rw [eq]

theorem average_full (ψ : ℝ → ℝ) :
    average (joint m.full 0) m.fullDensity ψ = average m.q m.h ψ := by
  rw [average,average,←m.independent_full,cut_embedding.lintegral_map]
  exact lintegral_congr_ae (m.full_equiv.symm.mono fun _ hx =>
    congrArg (fun a => ENNReal.ofReal (ψ |a-1|)) hx)

theorem norm_full (p : ℝ≥0∞) :
    eLpNorm (fun x => m.fullDensity x - 1) p (joint m.full 0) =
    eLpNorm (fun z => m.h z - 1) p m.q := by
  rw [←m.independent_full,eLpNorm_map_measure (m.h_m.sub measurable_const).aestronglyMeasurable
    (m_cut _).aemeasurable]
  exact eLpNorm_congr_ae (m.full_equiv.symm.mono fun _ hx => congrArg (fun a => a-1) hx)

theorem lux_full (Φ : ℝ → ℝ) :
    lux Φ (joint m.full 0) (fun x => m.fullDensity x - 1) = lux Φ m.q (fun z => m.h z - 1) := by
  apply iInf_congr
  intro ε
  apply iInf_congr
  intro _
  change (⨅ (_ : average (joint m.full 0) m.fullDensity (fun x => Φ (x/ε)) ≤ 1),
    ENNReal.ofReal ε) = _
  rw [m.average_full]
  rfl

end Mixture

end CutOverlaps.History.Tail
end

/-! Exact weak constant and logarithmic second moment under a uniform input rank. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Digit
open Finset

theorem bottom {N : ℕ} (i : Fin N) : c N ≤ rank i := by
  have h := Nat.zero_lt_of_lt i.isLt
  have low := (by norm_num : (0:ℝ) ≤ 1/2).trans (ratio h).1
  rw [rank,term,←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast i.isLt)) low

theorem square_total {N : ℕ} (h : 0 < N) :
    (∑ i : Fin N, rank i ^ 2) ≤ N * (1 + Real.log N) := by
  have a : (∑ i : Fin N, rank i ^ 2) = c N ^ 2 * N * harmonic N := by
    simp_rw [rank_square,div_eq_mul_inv]
    rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun n : ℕ => (n+1:ℝ)⁻¹)]
    simp [harmonic]
  have b : c N ^ 2 ≤ 1 := by
    nlinarith only [(ratio h).1,(ratio h).2.1]
  have hn : (0:ℝ) ≤ harmonic N := by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg (fun _ _ => by positivity)
  rw [a]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) b) (harmonic_le_one_add_log N) hn
    (Nat.cast_nonneg N)

def above (N : ℕ) (t : ℝ) : Finset (Fin N) := univ.filter (fun i => t < rank i)
def fraction (N : ℕ) (t : ℝ) := ((above N t).card : ℝ) / N

theorem upper {N : ℕ} (h : 0 < N) (t : ℝ) (ht : 0 < t) :
    t^2 * fraction N t ≤ c N ^ 2 := by
  by_cases hh : (above N t).Nonempty
  · obtain ⟨i,hi,top⟩ := exists_max_image (above N t) id hh
    have card : (above N t).card ≤ i.val + 1 := by
      rw [←Fin.card_Iic]
      exact card_le_card (fun j hj => Finset.mem_Iic.mpr (top j hj))
    have low : t < rank i := (mem_filter.mp hi).2
    have a := pow_le_pow_left₀ ht.le low.le 2
    rw [rank_square,le_div_iff₀ (by positivity)] at a
    rw [fraction,←mul_div_assoc,div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast card) (sq_nonneg t)).trans a
  · rw [fraction,Finset.not_nonempty_iff_eq_empty.mp hh]
    simpa using sq_nonneg (c N)

theorem sharp {N : ℕ} (h : 0 < N) :
    IsLUB ((fun t => t^2 * fraction N t) '' Ioi (0:ℝ)) (c N ^ 2) := by
  constructor
  · rintro _ ⟨t,ht,rfl⟩
    exact upper h t ht
  intro a ha
  have p := (by norm_num : (0:ℝ) < 1/2).trans_le (ratio h).1
  apply le_of_tendsto ((show Tendsto id (𝓝[<] (c N)) (𝓝 (c N)) from nhdsWithin_le_nhds).pow 2)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds p)] with t ht hlo
  have e : above N t = Finset.univ := by
    exact filter_true_of_mem (fun i _ => (mem_Iio.mp ht).trans_le (bottom i))
  have u : fraction N t = 1 := by
    rw [fraction,e,card_univ,Fintype.card_fin,div_self (by positivity)]
  have v := ha (show t^2 * fraction N t ∈ (fun y => y^2 * fraction N y) '' Ioi (0:ℝ)
    from ⟨t,hlo,rfl⟩)
  rwa [u,mul_one] at v

end Digit

end CutOverlaps.History.Tail
end

/-! A sufficient criterion on the conditional kernels alone for the sharp limit at every member and for all four limiting assertions about the density on paths. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

open Junction MobiusOverlaps.Cuts CommonStates.Process
variable {A : Type*} [MeasurableSpace A]
variable {m : ℕ → Mixture (Stream A) (Stream A) ℕ} {Φ : ℝ → ℝ}

structure Charges (m : ℕ → Mixture (Stream A) (Stream A) ℕ) (Φ : ℝ → ℝ) where
  r : ∀ n, Levels (m n)
  finite : ∀ n, (r n).budget ≠ ∞
  small : Tendsto (fun n => (r n).budget) atTop (𝓝 0)
  fixed : ∀ n, Tendsto (r n).peaks.charge atTop (𝓝 (1/4))
  cap : ℕ → ℝ
  bound : ∀ n j, (r n).peaks.charge j ≤ cap n
  sharp : Tendsto cap atTop (𝓝 (1/4))
  powers : Tendsto (fun n => (r n).tariff (fun x => x ^ powerIndex n)) atTop (𝓝 0)
  young : Tendsto (fun n => (r n).tariff (fun x => Φ (zoom n * x))) atTop (𝓝 0)

namespace Charges
variable (c : Charges m Φ)
include c

theorem critical (n : ℕ) :
    IsBoundedUnder (· ≤ ·) atTop (profile (joint (m n).full 0) (m n).fullDensity) ∧
    limsup (profile (joint (m n).full 0) (m n).fullDensity) atTop = 1/4 := by
  have eq : profile (joint (m n).full 0) (m n).fullDensity = profile (m n).q (m n).h :=
    (m n).profile_full id
  rw [eq]
  exact (m n).exact_quarter (c.r n).peaks
    (ne_top_of_le_ne_top (c.finite n) (c.r n).off_peak) (c.fixed n)

theorem weak_limit :
    Tendsto (fun n => weak (joint (m n).full 0) (centered (m n).fullDensity))
      atTop (𝓝 (1/4)) := by
  simp only [Mixture.weak_full]
  exact Levels.weak_zero c.r c.small c.sharp c.bound

theorem moment {u : ℝ} (lo : 1 ≤ u) (hi : u < 2) :
    Tendsto (fun n => eLpNorm (fun x => (m n).fullDensity x - 1)
      (ENNReal.ofReal u) (joint (m n).full 0)) atTop (𝓝 0) := by
  simp only [Mixture.norm_full]
  exact Levels.norm_zero c.r c.small c.powers lo hi

theorem modular (h : Young Φ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => average (joint (m n).full 0) (m n).fullDensity (fun x => Φ (x/ε)))
      atTop (𝓝 0) := by
  simp only [Mixture.average_full]
  exact Levels.modular_zero c.r c.small h c.young he

theorem luxemburg (h : Young Φ) :
    Tendsto (fun n => lux Φ (joint (m n).full 0) (fun x => (m n).fullDensity x - 1))
      atTop (𝓝 0) := by
  simp only [Mixture.lux_full]
  exact Levels.lux_zero c.r c.small h c.young

end Charges

end CutOverlaps.History.Tail
end

/-! Uniform finite inputs, tested and pushed through arbitrary relabellings. In particular the shifted cyclic ranks truly have the stated law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Digit
variable {N : ℕ} [NeZero N]

abbrev flat (N : ℕ) := uniformOn (Set.univ : Set (Fin N))

omit [NeZero N] in
theorem single (i : Fin N) : flat N {i} = 1 / N := by
  rw [flat,uniformOn_univ,Fintype.card_fin,Measure.count_singleton]

theorem flat_prob : IsProbabilityMeasure (flat N) where
  measure_univ := by
    rw [flat,uniformOn_univ,Fintype.card_fin,←Finset.coe_univ,Measure.count_apply_finset,
      Finset.card_univ,Fintype.card_fin,
      ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)) (by finiteness)]

omit [NeZero N] in
theorem relabel (e : Equiv.Perm (Fin N)) : (flat N).map e = flat N := by
  refine Measure.ext_of_singleton (fun i => ?_)
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),
    show e ⁻¹' {i} = {e.symm i} from Set.ext fun _ => e.apply_eq_iff_eq_symm_apply,single,single]

theorem flat_rank :
    ∫⁻ i : Fin N, ENNReal.ofReal (rank i) ∂flat N = 1 := by
  have low (i : Fin N) : 0 ≤ rank i := (by norm_num : (0:ℝ) ≤ 1/2).trans (limits _).1
  rw [lintegral_fintype]
  simp_rw [single]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg fun i _ => low i,
    rank_total (NeZero.pos N),ENNReal.ofReal_natCast,mul_one_div,
    ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)) (by finiteness)]

theorem flat_square :
    ∫⁻ i : Fin N, squareCost (rank i) ∂flat N ≤ ENNReal.ofReal (1+Real.log N) := by
  rw [lintegral_fintype]
  simp_rw [single,squareCost]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal (square_total (NeZero.pos N))) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,mul_comm (N:ℝ≥0∞),
    mul_assoc,mul_one_div,ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)) (by finiteness),mul_one]

omit [NeZero N] in
theorem flat_distribution (t : ℝ) :
    (flat N).real {i | t < rank i} = fraction N t := by
  have e : {i : Fin N | t < rank i} = ↑(above N t) := by ext; simp [above]
  rw [e,measureReal_def,flat,uniformOn_univ,Measure.count_apply_finset,Fintype.card_fin,
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast]
  rfl

theorem diff_distribution :
    ((flat N).prod (flat N)).map (fun z => z.1 - z.2) = flat N := by
  haveI := flat_prob (N := N)
  refine Measure.ext_of_singleton (fun i => ?_)
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _),Measure.prod_apply
    (MeasurableSet.of_discrete)]
  have e (x : Fin N) :
      flat N (Prod.mk x ⁻¹' ((fun z : Fin N × Fin N => z.1 - z.2) ⁻¹' {i})) = flat N {i} := by
    have a := congrArg (fun μ : Measure (Fin N) => μ {i}) (relabel (Equiv.subLeft x))
    dsimp only at a
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)] at a
    exact a
  simp_rw [e]
  rw [lintegral_const,measure_univ,mul_one]

end Digit

end CutOverlaps.History.Tail
end

/-! A full-support cyclic coupling, with explicitly uniform marginals and measurable likelihood on the finite difference space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical ENNReal
namespace CutOverlaps.History.Tail

variable {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y]

namespace Digit
variable {N : ℕ} [NeZero N]

def entry (N : ℕ) [NeZero N] (z : Fin N × Fin N) := ENNReal.ofReal (rank (z.1 - z.2))

theorem line (e : Equiv.Perm (Fin N)) :
    ∫⁻ i : Fin N, ENNReal.ofReal (rank (e i)) ∂flat N = 1 := by
  rw [←lintegral_map (measurable_of_countable (fun i => ENNReal.ofReal (rank i)))
    (measurable_of_countable e),relabel,flat_rank]

theorem left_line (x : Fin N) : ∫⁻ y, entry N (x,y) ∂flat N = 1 := line (Equiv.subLeft x)
theorem right_line (y : Fin N) : ∫⁻ x, entry N (x,y) ∂flat N = 1 := line (Equiv.subRight y)

theorem positive (z : Fin N × Fin N) : 1/2 ≤ entry N z := by
  have lo := ENNReal.ofReal_le_ofReal (limits (z.1-z.2)).1
  simpa only [entry,ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2),
    ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using lo

def pair (N : ℕ) [NeZero N] : Tile (Fin N) (Fin N) where
  left := flat N
  right := flat N
  left_prob := flat_prob
  right_prob := flat_prob
  K := entry N
  known := measurable_of_countable _
  unit := by
    haveI := flat_prob (N := N)
    rw [lintegral_prod _ (measurable_of_countable _).aemeasurable]
    simp only [left_line,lintegral_const,measure_univ,mul_one]
  low := Eventually.of_forall fun z => (by norm_num : (1:ℝ≥0∞)/4 ≤ 1/2).trans (positive z)

theorem pair_first : (pair N).joint.fst = flat N := by
  rw [(pair N).first,show (pair N).row = 1 from funext left_line,withDensity_one]
  rfl

theorem pair_second : (pair N).joint.snd = flat N := by
  rw [(pair N).second,show (pair N).col = 1 from funext right_line,withDensity_one]
  rfl

def full (N : ℕ) [NeZero N] : Center (pair N) where
  event := Set.univ
  known := MeasurableSet.univ
  unbiased := Eventually.of_forall fun z => by
    rw [Tile.independent,show (pair N).row z.1 = 1 from left_line z.1,
      show (pair N).col z.2 = 1 from right_line z.2,one_mul]

theorem pair_k (z : Fin N × Fin N) : (pair N).k z = rank (z.1-z.2) :=
  ENNReal.toReal_ofReal ((by norm_num : (0:ℝ) ≤ 1/2).trans (limits _).1)

theorem pair_square :
    ∫⁻ z, squareCost ((pair N).k z) ∂(pair N).base ≤ ENNReal.ofReal (1+Real.log N) := by
  have e := flat_square (N := N)
  rw [←diff_distribution,lintegral_map (measurable_of_countable _) (measurable_of_countable _)] at e
  simp only [pair_k]
  exact e

end Digit

end CutOverlaps.History.Tail
end
