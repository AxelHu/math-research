import SliceOscillations.Orbit.UniformOrbit
import Mathlib.Topology.UrysohnsLemma

/-! Uniform lower means of a nonnegative observable restricted to open arcs.
No measurability of the observable is required. All continuous tests come
from the angular rotation in Preprint 194. -/

noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

namespace QuarterSlices.Frequencies

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open SliceOscillations SliceOscillations.Rotation SliceOscillations.Branches
open SliceOscillations.Distribution SliceOscillations.Orbit UniformOrbit

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

def arc (a b : ℝ) : Set Torus := (fun x : ℝ => (x:Torus)) '' Ioo a b

def rate (f : Torus → ℝ) (w : ℝ) : Prop :=
  ∀ K : ℝ, K * (2 * Real.pi) < w → ∀ᶠ n in atTop, ∀ x, K < block f x n

def gain (f : Torus → ℝ) (a b w : ℝ) := rate ((arc a b).indicator f) w

theorem rate.move {f g : Torus → ℝ} {r s : ℝ}
    (h : rate f r) (m : ∀ x, f x ≤ g x) (l : s ≤ r) : rate g s := by
  intro K p
  filter_upwards [h K (p.trans_le l)] with n hn x
  exact (hn x).trans_le (UniformOrbit.mono m x n)

theorem rate.add {f g : Torus → ℝ} {r s : ℝ}
    (h : rate f r) (j : rate g s) : rate (fun x => f x + g x) (r+s) := by
  intro K p
  have z := Real.two_pi_pos
  let A := ((K * (2*Real.pi) + r - s)/2) / (2*Real.pi)
  have t : A * (2*Real.pi) = (K * (2*Real.pi) + r - s)/2 := div_mul_cancel₀ _ z.ne'
  filter_upwards [h A (by linarith),j (K-A) (by linarith)] with n a b x
  have e : block (fun y => f y + g y) x n = block f x n + block g x n := by
    simp only [block,Averages.Maximal.avg,Finset.sum_add_distrib,mul_add]
  rw [e]
  linarith only [a x,b x]

theorem arc_open (a b : ℝ) : IsOpen (arc a b) := by
  have h : IsOpenMap (fun x : ℝ => (x:Torus)) := QuotientAddGroup.isOpenMap_coe
  exact h _ isOpen_Ioo

theorem piece_volume {a b δ : ℝ} (len : b ≤ a + 2*Real.pi) (p : 0 < δ) :
    b - a - 2*δ ≤
      volume.real ((fun x : ℝ => (x:Torus)) '' Icc (a+δ) (b-δ)) := by
  let f := fun x : ℝ => (x:Torus)
  let I := Icc (a+δ) (b-δ)
  let K := f '' I
  have cont : Continuous f := AddCircle.continuous_mk' _
  have ms : MeasurableSet K := (isCompact_Icc.image cont).measurableSet
  have sub : I ⊆ f ⁻¹' K ∩ Ioc a (a+2*Real.pi) := by
    intro x hx
    exact ⟨mem_image_of_mem _ hx,by linarith [hx.1],by linarith [hx.2]⟩
  have mp : MeasurePreserving f (volume.restrict (Ioc a (a+2*Real.pi))) volume :=
    AddCircle.measurePreserving_mk _ _
  have e := mp.measure_preimage ms.nullMeasurableSet
  rw [Measure.restrict_apply (cont.measurable ms)] at e
  have lt : volume I ≤ volume K := (measure_mono sub).trans_eq e
  have u : volume.real I ≤ volume.real K := ENNReal.toReal_mono (measure_ne_top _ _) lt
  rw [show I = Icc (a+δ) (b-δ) from rfl,Real.volume_real_Icc] at u
  exact (show b-a-2*δ = b-δ-(a+δ) by ring).trans_le ((le_max_left _ _).trans u)

theorem local_gain {f : Torus → ℝ} {a b d : ℝ}
    (len : b ≤ a + 2*Real.pi) (p : 0 ≤ d) (h : ∀ x ∈ arc a b, d ≤ f x) :
    gain f a b ((b-a)*d) := by
  intro K margin
  let δ := ((b-a)*d - K*(2*Real.pi))/(2*(2*d+1))
  have dp : 0 < δ := div_pos (sub_pos.mpr margin) (by positivity)
  have e : δ * (2*(2*d+1)) = (b-a)*d-K*(2*Real.pi) :=
    div_mul_cancel₀ _ (by positivity)
  have slack : K*(2*Real.pi) < (b-a-2*δ)*d := by nlinarith [mul_nonneg dp.le p]
  let I := (fun x : ℝ => (x:Torus)) '' Icc (a+δ) (b-δ)
  have c : Continuous (fun x : ℝ => (x:Torus)) := AddCircle.continuous_mk' _
  have closed : IsCompact I := isCompact_Icc.image c
  have sub : I ⊆ arc a b := image_mono fun x hx => ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨u,one,zero,_,rng⟩ := exists_continuous_one_zero_of_isCompact closed
    (arc_open a b).isClosed_compl (disjoint_compl_right_iff_subset.mpr sub)
  let g := fun x => u x * d
  have gc : Continuous g := u.continuous.mul continuous_const
  have gl : I.indicator (fun _ => d) ≤ g := by
    intro x
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      simp [g,one hx]
    rw [indicator_of_notMem hx]
    exact mul_nonneg (rng x).1 p
  have gh : ∀ x, g x ≤ (arc a b).indicator f x := by
    intro x
    by_cases hx : x ∈ arc a b
    · rw [indicator_of_mem hx]
      exact (mul_le_of_le_one_left p (rng x).2).trans (h x hx)
    rw [indicator_of_notMem hx]
    simp [g,zero (mem_compl hx)]
  have mass : volume.real I * d ≤ ∫ x, g x := by
    have m : MeasurableSet I := closed.measurableSet
    have gi : Integrable g volume := integrableOn_univ.mp (gc.continuousOn.integrableOn_compact isCompact_univ)
    have t := integral_mono ((integrable_const d).indicator m) gi gl
    rwa [integral_indicator_const d m,smul_eq_mul] at t
  have target : K < ErgodicMean.mean volume g := by
    have z : (volume : Measure Torus).real univ = 2 * Real.pi := by
      rw [Measure.real_def, AddCircle.measure_univ, ENNReal.toReal_ofReal Real.two_pi_pos.le]
    rw [ErgodicMean.mean,z,lt_div_iff₀ Real.two_pi_pos]
    exact (slack.trans_le (mul_le_mul_of_nonneg_right (piece_volume len dp) p)).trans_le mass
  filter_upwards [UniformOrbit.uniform gc target] with n hn x
  exact (hn x).trans_le (UniformOrbit.mono gh x n)

theorem join {f : Torus → ℝ} {a c b r s : ℝ} (nn : ∀ x, 0 ≤ f x)
    (l : a ≤ c) (u : c ≤ b) (len : b ≤ a + 2*Real.pi)
    (h : gain f a c r) (j : gain f c b s) : gain f a b (r+s) := by
  have d : Disjoint (arc a c) (arc c b) := by
    rw [disjoint_left]
    rintro x ⟨v,hv,rfl⟩ ⟨w,hw,eq⟩
    have t : w = v := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=a) (p:=2*Real.pi)
      ⟨l.trans hw.1.le,hw.2.trans_le len⟩
      ⟨hv.1.le,hv.2.trans_le (u.trans len)⟩).mp eq
    linarith [hw.1,hv.2]
  have A : arc a c ⊆ arc a b := image_mono (Ioo_subset_Ioo le_rfl u)
  have B : arc c b ⊆ arc a b := image_mono (Ioo_subset_Ioo l le_rfl)
  refine (rate.add h j).move ?_ le_rfl
  intro x
  by_cases hx : x ∈ arc a c
  · have no : x ∉ arc c b := disjoint_left.mp d hx
    rw [indicator_of_mem hx,indicator_of_notMem no,indicator_of_mem (A hx),add_zero]
  rw [indicator_of_notMem hx,zero_add]
  by_cases hy : x ∈ arc c b
  · rw [indicator_of_mem hy,indicator_of_mem (B hy)]
  rw [indicator_of_notMem hy]
  exact indicator_nonneg (fun y _ => nn y) x

end QuarterSlices.Frequencies
