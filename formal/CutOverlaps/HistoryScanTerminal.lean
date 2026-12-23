import CutOverlaps.HistoryScanRatios

/-! Localized two-coordinate oscillation. Losing any fixed
amount of joint entropy forces a translation in at least one
of the coordinate directions. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components

open Step.Plane
variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (c f : X → GridPoint)

theorem average_le {d : ℕ} {g : ℤ → ℝ} {s : ℝ} {z : ℤ}
    (hd : 0 < d) (h : ∀ i : ℕ, i < d → g (z+i) ≤ s) :
    Step.average d g z ≤ s := by
  apply (div_le_iff₀ (show (0:ℝ)<d by positivity)).mpr
  rw [mul_comm]
  simpa using Finset.sum_le_card_nsmul (Finset.range d)
    (fun i : ℕ => g (z+i)) s (fun i hi => h i (Finset.mem_range.mp hi))

theorem nine_terminal (v : ℕ)
    (close : ∀ x, ∀ i : ℕ, i < 2^v → ∀ j : ℕ, j < 2^v →
      ∀ y ∈ box f (2^v) (2^v) ((f x).1+i,(f x).2+j), c y - c x ∈ near) :
    Step.Plane.square μ f v + Dictionary.price μ c * Real.log 2 ≤ 9 := by
  rw [Step.Plane.square,Step.Plane.level,Dictionary.price,entropy,setIntegral_univ,←integral_mul_const,
    ←integral_add Integrable.of_finite Integrable.of_finite]
  refine le_trans ?_ (cost_nine μ c)
  apply integral_mono_ae Integrable.of_finite Integrable.of_finite
  filter_upwards [Angles.live_ae μ (Dictionary.label f),Angles.live_ae μ (Dictionary.label c)]
    with x live active
  simp only [score,pointCost,pair_unit,blank_at,univ_inter,probReal_univ,
    bits,Real.log_one,neg_zero,zero_div,sub_zero,div_mul_cancel₀ _ log_two_pos.ne']
  change _ + -Real.log (μ.real {y | c y = c x}) ≤ _
  rw [←sub_eq_add_neg,sub_le_iff_le_add]
  unfold Step.Plane.potential smooth
  refine average_le (d := 2^v) (by positivity) fun j hj =>
    average_le (d := 2^v) (by positivity) fun i hi => ?_
  exact sub_le_iff_le_add.mp (box_nine μ c f (d:=2^v) (x:=x) (i:=i) (j:=j) (close x i hi j hj) live active hi hj)

def pairDigit (v : ℕ) (x : ℂ) : GridPoint := (digit v 0 x.re, digit v 0 x.im)

theorem square_telescope (Z : X → ℂ) (u v : ℕ) :
    let z := pairDigit (u+v) ∘ Z
    let y := pairDigit u ∘ Z
    (v - (Dictionary.price μ z - Dictionary.price μ y)/2) * Real.log 2 - 5 ≤
      ∑ k ∈ Finset.range v, contrast μ z (2^k) := by
  intro z y
  have a := nine_terminal μ y z v (by
    intro x i hi j hj t ht
    have aux {i : ℕ} (h : i < 2^v) {g : ℂ → ℝ}
        (w : t ∈ Step.window (fun b => digit (u+v) 0 (g (Z b))) (2^v)
          (digit (u+v) 0 (g (Z x))+i)) :
        digit u 0 (g (Z t)) - digit u 0 (g (Z x)) ∈ Finset.Icc (-1) 1 := by
      have h' := Clock.adjacent (i := i) (v := v) (u := u) (x := g (Z x)) (y := g (Z t)) h w
      have l := neighbor_le (θ:=0) h'
      rw [abs_sub_comm] at h'
      have r := neighbor_le (θ:=0) h'
      exact Finset.mem_Icc.mpr (by omega)
    exact Finset.mem_product.mpr ⟨aux (g := Complex.re) hi ht.1,aux (g := Complex.im) hj ht.2⟩)
  have start : Step.Plane.square μ z 0 = -Dictionary.price μ z * Real.log 2 := by
    simpa [Step.Plane.square,Step.Plane.level] using Step.Plane.initial μ z
  have h := Finset.sum_le_sum (s := Finset.range v) (fun k _ => square_step μ z k)
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      Finset.sum_range_sub,start,← Finset.mul_sum] at h
  linarith only [a,h]

end CutOverlaps.History.Sets.Scan
