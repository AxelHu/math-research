import CutOverlaps.PairSliceRefine
import CutOverlaps.PairMetricSlope

/-! The pointwise chain rule isolates the surprise of a grid
conditioned on a finite reading of the factor. The rates come
from the two presentations separately. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Information Angles

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
    (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]

variable {Y J : Type*} [MetricSpace Y] [MeasurableSpace Y]
    {g : A → Action Y} {t : Presentation g J} (e : ScaleData t p)

omit [Nonempty A] in
theorem chain_score (p : Process A) (n : ℕ) (G R : Cells (Path A)) (x : Path A) :
    score p.law univ G R x = bill p R n x - bill p (R.pair G) n x +
      score p.law univ G (R.pair (words A n)) x := by
  simp only [score,bill,Cells.regroup R G (words A n)]
  ring

omit [CompactSpace X] [BorelSpace X] [Fintype A] [MeasurableSingletonClass A] [Fintype I] [Nonempty A] in
theorem pull_equation (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x)
    (S : Cells Y) :
    (s.observed d.meas).read (S.read mψ) = S.read e.meas := by
  apply Cells.ext
  intro x
  ext y
  change ψ (s.point y) ∈ S.atPoint (ψ (s.point x)) ↔ t.point y ∈ S.atPoint (t.point x)
  rw [factor,factor]

omit [CompactSpace X] in
theorem joint_lower (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x)
    (L : ℕ → ℕ) (S : ℕ → Cells Y) {u : ℝ}
    (lt : u < hiddenRate p (s.observed d.meas)) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      n*u ≤ bill p (((S n).read e.meas).pair (s.coding.cell 0 (L n))) n x := by
  choose G eq using fun n => s.grid_reading d.meas 0 (L n)
  have low := observed_lower s d.meas (fun n => ((S n).read mψ).pair (G n)) p lt
  simp only [Observation.combine,pull_equation d e ψ mψ factor,eq] at low
  exact low

variable [BorelSpace Y] [CompactSpace Y]

theorem finite_lower {L : ℕ → ℕ} {a u : ℝ} (above : d.χ < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n)
    (S : ℕ → Cells Y) (lt : u < d.projected - e.projected) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      n*u ≤ score p.law univ (s.coding.cell 0 (L n)) ((S n).read e.meas) x := by
  let δ := (d.projected - e.projected - u)/2
  have pos : 0 < δ := half_pos (sub_pos.mpr lt)
  have low := observed_lower t e.meas S p (sub_lt_self _ pos)
  let Q := fun n => ((S n).read e.meas).pair (s.coding.cell 0 (L n))
  have up := d.refined_upper above fine (Z := Q) (fun _ => Cells.snd _ _)
    (lt_add_of_pos_right _ pos)
  have slope : u = (hiddenRate p (t.observed e.meas) - δ) -
      (hiddenRate p (s.observed d.meas) + δ) := by
    unfold δ projected
    linarith only [s.history_identity d.meas d.inj p,t.history_identity e.meas e.inj p]
  filter_upwards [low,up,ae_all_iff.mpr (fun n => score_nonnegative p.law
    (s.coding.cell 0 (L n)) (((S n).read e.meas).pair (words A n)))] with x hl hu nn
  filter_upwards [hl,hu] with n hn hm
  rw [chain_score p n,slope,mul_sub]
  exact (sub_le_sub hn hm).trans (le_add_of_nonneg_right (nn n))


variable [Fintype J]

theorem finite_upper (ψ : X → Y) (mψ : Measurable ψ) (factor : ∀ x, ψ (s.point x) = t.point x)
    {L M : ℕ → ℕ} {a b u : ℝ} (below : a < d.χ)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a) (above : e.χ < b)
    (fine : ∀ᶠ n in atTop, n*b ≤ M n) (S : ℕ → Cells Y)
    (refines : ∀ n, ((S n).read e.meas).refines (t.coding.cell 0 (M n)))
    (lt : d.projected - e.projected < u) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      score p.law univ (s.coding.cell 0 (L n)) ((S n).read e.meas) x ≤ n*u := by
  let δ := (u - (d.projected - e.projected))/3
  have pos : 0 < δ := div_pos (sub_pos.mpr lt) (by norm_num)
  have low := d.joint_lower e ψ mψ factor L S (sub_lt_self _ pos)
  have up := e.refined_upper above fine refines (lt_add_of_pos_right _ pos)
  have rows := d.refined_rows below coarse (fun n => (S n).read e.meas) pos
  have slope : u = (hiddenRate p (t.observed e.meas) + δ) -
      (hiddenRate p (s.observed d.meas) - δ) + δ := by
    unfold δ projected
    linarith only [s.history_identity d.meas d.inj p,t.history_identity e.meas e.inj p]
  filter_upwards [low,up,rows] with x hl hu hr
  filter_upwards [hl,hu,hr] with n hn hm hc
  rw [chain_score p n,slope,mul_add,mul_sub]
  exact add_le_add (sub_le_sub hm hn) hc


end CutOverlaps.Phase.ScaleData
