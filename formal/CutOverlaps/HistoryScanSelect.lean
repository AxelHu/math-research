import CutOverlaps.HistoryScanWhole

/-! Choose the last dyadic level for which all node
coordinates still fit. Its relative separation is at least
one half independently of the width of the tier. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

open Disks Newton
variable {d v w j t H : ℕ} {z : Fin d → ℂ} {B : ℝ}
local notation "W" => RealMultipliers.word φ

variable {q : Pack A} {L h a b : ℕ} {e β : ℝ} {x y : Path q.R}

theorem Band.limit [Fintype A] (p : Normal F K D I V i r)
    {T : Set (Path q.R)} (bound : Band q φ I l a b T)
    (hx : x ∈ T) : Frame.charge φ (stem q l x) ≤ b := by
  let f := W (stem q l x)
  have hd : DifferentiableAt ℂ f 0 :=
    (F.hol _ 0 (p.core.sub p.zero)).differentiableAt
  have conv : Tendsto (fun z => 2^b * ‖dslope f 0 z‖) (𝓝[≠] (0:ℂ))
      (𝓝 (2^b * ‖deriv f 0‖)) := by
    rw [← dslope_same]
    exact (((continuousAt_dslope_same.mpr hd).norm.tendsto).mono_left
      nhdsWithin_le_nhds).const_mul _
  have low : 1 ≤ 2^b*‖deriv f 0‖ := by
    refine ge_of_tendsto conv ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp p.room)] with z hz hi
    have nz : z ≠ 0 := hz
    have step := bound.lower x hx z hi 0 (interior_subset p.room)
    rw [←q.row_path] at step
    change dist z 0 ≤ (2:ℝ)^b * dist (f z) (f 0) at step
    rw [dist_eq_norm (f z),Newton.same,norm_mul,←dist_eq_norm,mul_left_comm] at step
    exact (le_mul_iff_one_le_right (dist_pos.mpr nz)).mp step
  have price : period b ≤ ‖deriv f 0‖ := by
    rw [period,tolerance_nat,one_div,inv_pow,inv_le_iff_one_le_mul₀ (by positivity)]
    rwa [mul_comm]
  exact (anti (period_pos _) price).trans (scale_bits _).le

theorem select {X : Type} (f : X → ℝ) (small : ∀ j, f j ≤ period v)
    (large : ∃ j, period (v+b) < f j) :
    ∃ u, v ≤ u ∧ u ≤ v+b ∧ (∀ j, f j ≤ period u) ∧ ∃ j, period u / 2 ≤ f j := by
  induction b generalizing v with
  | zero =>
    obtain ⟨j,hj⟩ := large
    exact (not_lt.mpr (small j) hj).elim
  | succ b ih =>
    by_cases more : ∀ j, f j ≤ period (v+1)
    · rw [show v + (b+1) = v+1+b by omega] at large
      obtain ⟨u,lo,hi,val,found⟩ := ih more large
      exact ⟨u,by omega,by omega,val,found⟩
    push Not at more
    obtain ⟨j,hj⟩ := more
    refine ⟨v,le_rfl,by omega,small,j,?_⟩
    have half : period 1 = 1/2 := by rw [period,tolerance_nat,pow_one]
    rw [Clock.split_period,half] at hj
    linarith only [hj]

end CutOverlaps.History.Sets.Scan
