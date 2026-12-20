import PriorityChains.Greedy

/-! An exact decomposition of the nonnegative gap in the recursive budget. -/

noncomputable section
namespace PriorityChains
open Finset MeasureTheory ThreeIndicators.Priority

def summand (h p d m g : ℝ) := (h*(d-p*m)^2+h^2*g)

theorem summand_nonneg {h g : ℝ} (hh : 0 < h) (hg : 0 ≤ g) (p d m : ℝ) :
    0 ≤ summand h p d m g := by unfold summand; positivity

theorem summand_zero {h g p d m : ℝ} (hh : 0 < h) (hg : 0 ≤ g) :
    summand h p d m g = 0 ↔ d=p*m ∧ g=0 := by
  rw [summand,add_eq_zero_iff_of_nonneg (by positivity) (by positivity)]
  simp [hh.ne',sub_eq_zero]

theorem scalar_gap {h p : ℝ} (hh : 0 < h) (hp : 0 < p) (m d L C D s : ℝ) :
    (h*d^2+h^2*C)/p + s^2*p*D - 2*s*(h*(d*m+L)) =
      summand h (s*p) d m (C+(s*p/h)^2*(D-h*m^2)-2*(s*p/h)*L) / p := by
  unfold summand
  field_simp
  ring

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {T : ι → Set Ω} {h w : ι → ℝ}

def gap (μ : Measure Ω) (T : ι → Set Ω) (h w : ι → ℝ)
    (S : Finset ι) (f : ℝ → ℝ) (s D : ℝ) :=
  bound h w S.card S f + s^2 * D - 2*s*mass μ T h S f

def residual (μ : Measure Ω) (T : ι → Set Ω) (h w : ι → ℝ)
    (S : Finset ι) (f : ℝ → ℝ) (s D : ℝ) (i : ι) :=
  let p := w i / total w S
  let b := μ.real (available T (i,S))
  summand (h i) (s*p) (f (total h S)) b
    (gap μ T h w (S.erase i) (step f (total h S)) (s*p/h i) (D-h i*b^2)) / p

theorem gap_nonneg (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) {S : Finset ι} {D : ℝ} (hd : charges μ T h S D)
    (f : ℝ → ℝ) (s : ℝ) : 0 ≤ gap μ T h w S f s D :=
  sub_nonneg.mpr (recursive_budget hh hw hT S hd f s)

theorem gap_eq (hh : ∀ i, 0 < h i) (hw : ∀ i, 0 < w i)
    (hT : ∀ i, MeasurableSet (T i)) {S : Finset ι} (hs : S.Nonempty)
    (f : ℝ → ℝ) (s D : ℝ) :
    gap μ T h w S f s D = ∑ i ∈ S, residual μ T h w S f s D i := by
  have hW : 0 < total w S := sum_pos (fun i _ => hw i) hs
  have hp : ∑ i ∈ S, (w i / total w S) = 1 := by
    rw [← sum_div]
    exact div_self hW.ne'
  have hwD : s^2*D = ∑ i ∈ S, s^2*(w i / total w S)*D := by
    rw [← sum_mul,← mul_sum,hp,mul_one]
  have hc : S.card = S.card-1+1 := by
    have := card_pos.mpr hs
    omega
  rw [gap,mass_split μ hT,mul_sum,hwD,hc,bound,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  rw [scalar_gap (hh i) (div_pos (hw i) hW)]
  dsimp only [residual,gap]
  rw [card_erase_of_mem hi]

end PriorityChains
