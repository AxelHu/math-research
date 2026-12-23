import CutOverlaps.HistoryTailSlope

/-! Mean logarithmic derivative loss in the stationary law of the
separated subsystem. The one-step mean is finite and positive, with
an entropy ratio at least the target exponent. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

namespace Sep

variable (p : Sep D a)

variable (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

def mean (U : Piece G) := ∫ x, slope U x ∂p.law hol

def χ := p.avg (p.mean hol)

def rate := p.info / p.χ hol

theorem integrable (U : Piece G) : Integrable (slope U) (p.law hol) :=
  (slope_continuous hol U).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bounds (U : Piece G) : U.cost ≤ p.mean hol U ∧ p.mean hol U ≤ charge D U := by
  have low := integral_mono (μ := p.law hol) (integrable_const U.cost)
    (p.integrable hol U) (fun x => (slope_bounds D U x).1)
  have high := integral_mono (μ := p.law hol) (p.integrable hol U)
    (integrable_const (charge D U)) (fun x => (slope_bounds D U x).2)
  simpa only [integral_const,probReal_univ,one_smul,mean] using And.intro low high

theorem χ_pos : 0 < p.χ hol := by
  apply zero_lt_one.trans_le
  calc
    (1:ℝ) = ∑ i, p.w i * 1 := by rw [←Finset.sum_mul,p.total,one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((p.steep i).trans (p.bounds hol (p.piece i)).1) (p.positive i).le

theorem rate_ge (pos : 0 ≤ a) : a ≤ p.rate hol := by
  rw [rate,le_div_iff₀ (p.χ_pos hol),χ,Draw.avg,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (p.positive i).le
  have h := Pressure.bits_le (p.positive i) (p.pay i)
  rw [tolerance,Pressure.bits_two_rpow] at h
  exact (mul_le_mul_of_nonneg_left (p.bounds hol _).2 pos).trans (le_neg.mpr h)

theorem integrate (f : unitInterval → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂p.law hol) =
      ∑ i, p.w i * (∫ x, f ((p.piece i).act x) ∂p.law hol) := by
  let q := p.system hol
  have id : Line.Iid.Invariant p.ν q.sys (p.law hol) :=
    Line.Iid.invariant p.ν q.sys q.output_measurable
  have h := Line.Iid.integrate p.ν q.sys (p.law hol) id f hf
  have eq (i : p.A) : Line.Iid.action q.sys i = (p.piece i).act :=
    funext fun x => Subtype.ext (original_eq G hol (p.piece i).value x)
  refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [p.weight]
  exact congrArg (fun F : unitInterval → unitInterval =>
    p.w i * ∫ x, f (F x) ∂p.law hol) (eq i)

theorem step (U : Piece G) :
    p.avg (fun V => p.mean hol (U.join V)) = p.mean hol U + p.χ hol := by
  have e (V : Piece G) : p.mean hol (U.join V) =
      (∫ x, slope U (V.act x) ∂p.law hol) + p.mean hol V := by
    have h := (slope_continuous hol U).comp (act_continuous V)
    simp only [mean,slope_join]
    exact integral_add (h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (p.integrable hol V)
  simp only [Draw.avg,e,mul_add,Finset.sum_add_distrib]
  exact congrArg (· + p.χ hol) (p.integrate hol _ (slope_continuous hol U)).symm

theorem balanced (U : Piece G) :
    p.toDraw.BalancedAt (fun V => p.rate hol * p.mean hol V) 1 U := by
  rw [Draw.BalancedAt,one_mul]
  have h := congrArg (fun t => p.rate hol * t) (p.step hol U)
  simp only [Draw.avg,Finset.mul_sum,mul_add] at h
  have id : p.rate hol * p.χ hol = p.info := div_mul_cancel₀ _ (p.χ_pos hol).ne'
  rw [id] at h
  exact Eq.trans (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _) h

theorem wald (n k : ℕ) :
    (p.restart n k).info = p.rate hol * (p.restart n k).avg (p.mean hol) := by
  have h := p.restart_balanced (p.balanced hol) n k (Piece.empty G)
  have z : p.mean hol (Piece.empty G) = 0 := by simp [mean,slope_empty]
  simp only [Draw.BalancedAt,Piece.empty_left,z,mul_zero,zero_add,one_mul] at h
  rw [←h,Draw.avg,Draw.avg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end Sep
end CutOverlaps.History.Tail
