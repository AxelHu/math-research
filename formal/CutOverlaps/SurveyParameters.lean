import CutOverlaps.SurveyScalars

noncomputable section

/-! Choose the remote margin and flag predictor
first. A single small threshold can then be used
for the absolute variance test and all the errors. -/

open Filter MeasureTheory
open scoped Topology
namespace CutOverlaps.Dictionary.Series
open Transfer

def error (C δ η : ℝ) := 2*η + C*bits (1-δ) + bits δ*η

variable (K : Type*) [Fintype K] (C : ℝ)

theorem packets_zero :
    Tendsto (fun l : ℕ => packets K 0 l C 0 C 0) atTop (𝓝 0) := by
  have h : Tendsto (fun l : ℕ => (2:ℝ)⁻¹ ^ l) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [packets,zero_mul,mul_zero,add_zero,zero_add] using
    (((h.mul_const (Frames.shifts K*(5*Fintype.card K*C))).const_mul 32).const_mul (Board.factor K))

theorem signal_zero :
    Tendsto (fun δ : ℝ => C*bits (1-δ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun δ : ℝ => 1-δ) (𝓝[>] 0) (𝓝 (1-0)) :=
    tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)
  have u := (((h.log (by norm_num)).neg).div_const (Real.log 2)).const_mul C
  simpa only [bits,sub_zero,Real.log_one,neg_zero,zero_div,mul_zero] using u

theorem choose {ε γ γ' : ℝ} (target : 0 < ε) (gap : γ' < γ) :
    ∃ (l : ℕ) (δ η : ℝ), 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      η*((l+Transfer.width K+1:ℕ):ℝ) ≤ 8*ε ∧
      packets K η l C η C η ≤ ε ∧ error C δ η ≤ γ-γ' := by
  obtain ⟨l,tail⟩ := ((packets_zero K C).eventually_lt_const target).exists
  have positive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  have bounded : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨δ,pos,small,cheap⟩ := (positive.and (bounded.and
    ((signal_zero C).eventually_lt_const (sub_pos.mpr gap)))).exists
  have hp : Tendsto (fun η : ℝ => packets K η l C η C η)
      (𝓝[>] 0) (𝓝 (packets K 0 l C 0 C 0)) := by
    have f : Continuous (fun η : ℝ => packets K η l C η C η) := by unfold packets; fun_prop
    exact f.continuousAt.continuousWithinAt
  have hc : Tendsto (fun η : ℝ => η*((l+Transfer.width K+1:ℕ):ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have z : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using z.mul_const ((l+Transfer.width K+1:ℕ):ℝ)
  have he : Tendsto (fun η : ℝ => error C δ η) (𝓝[>] 0) (𝓝 (C*bits (1-δ))) := by
    have f : Continuous (fun η : ℝ => error C δ η) := by unfold error; fun_prop
    have j : Tendsto (fun η : ℝ => error C δ η) (𝓝[>] 0) (𝓝 (error C δ 0)) :=
      f.continuousAt.continuousWithinAt
    simpa only [error,mul_zero,add_zero,zero_add] using j
  refine ⟨l,δ,?_⟩
  have hit : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < δ ∧ δ < 1 ∧ 0 < η ∧ η < 1 ∧
      η*((l+Transfer.width K+1:ℕ):ℝ) ≤ 8*ε ∧
      packets K η l C η C η ≤ ε ∧ error C δ η ≤ γ-γ' := by
    filter_upwards [positive,bounded,
      hc.eventually_lt_const (by positivity : 0 < 8*ε),hp.eventually_lt_const tail,
      he.eventually_lt_const cheap] with η h1 h2 h3 h4 h5
    exact ⟨pos,small,h1,h2,h3.le,h4.le,h5.le⟩
  exact hit.exists

end CutOverlaps.Dictionary.Series

/-! Combined lengths and entropies for a single
well-resolved schedule. -/

open Finset MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Dictionary.Series
open Transfer Lags

variable {A K Ω : Type*} [MeasurableSpace A] [Nonempty A] [Fintype K] [Fintype Ω]
    {p : Process A} {f : A → AddMonoid.End (Space K)} {c : A → Space K}
    {τ : A → ℝ} {b t N m : ℕ} {q : Schedule Ω N (t*b) m}
    {a : Series p f c τ b t q}
    {η δ C γ γ' ε : ℝ} {l : ℕ} (h : a.Bounds C γ η η)
include h

theorem Bounds.mask (small : η*((l+Transfer.width K+1:ℕ):ℝ) ≤ 8*ε) :
    q.cost (a.experiment η l) ≤ ε*((8*(t*b)*m:ℕ):ℝ) := by
  refine (a.size η l).trans ?_
  rw [size_formula,total]
  have v : 0 ≤ volume t b m := by unfold volume; positivity
  linarith only [mul_le_mul_of_nonneg_right h.count
    (by positivity : 0 ≤ ((l+Transfer.width K+1:ℕ):ℝ)),
    mul_le_mul_of_nonneg_right small v]

theorem Bounds.tail (pb : 0 < b) (pos : 0 < η) (long : 1/η ≤ (t:ℝ))
    (low : packets K η l C η C η ≤ ε) :
    (a.query η l).lost ≤ ε*volume t b m := by
  refine (a.lost pos.le l).trans ?_
  rw [tail_formula]
  have k := monotone K pos.le l h.horizon (high η pos pb (m := m) long) h.separate h.excess
  rw [homogeneous] at k
  exact k.trans (mul_le_mul_of_nonneg_right low (by unfold volume; positivity))

theorem Bounds.earn (l : ℕ) (pos : 0 < η) (hd : 0 < δ) (ds : δ < 1)
    (low : error C δ η ≤ γ-γ') :
    γ'*volume t b m ≤ (a.query η l).reward := by
  refine le_trans ?_ (a.reward pos.le hd ds l)
  rw [lower_formula]
  have d0 := bits_nonneg hd.le ds.le
  have d1 := bits_nonneg (sub_pos.mpr ds).le (sub_le_self _ hd.le)
  have v : 0 ≤ volume t b m := by unfold volume; positivity
  unfold error at low
  linarith only [mul_le_mul_of_nonneg_right low v,
    mul_le_mul_of_nonneg_right h.horizon d1,mul_le_mul_of_nonneg_left h.count d0,
    h.multipliers,h.excess,h.margin]

end CutOverlaps.Dictionary.Series
