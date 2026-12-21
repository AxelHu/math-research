import CutOverlaps.ListFrequency
import CutOverlaps.PointHidden

/-! Below the Lyapunov slope, a typical spelling determines
the output level up to a bounded list. Thus the remaining
conditional cell information is sublinear almost surely. -/

noncomputable section
open Set MeasureTheory Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

theorem prefix_rows {A X K : Type*} [MeasurableSpace A] [MetricSpace X] [CompactSpace X]
    [Fintype K] [MeasurableSingletonClass A] [Fintype A]
    {f : A → Action X} (s : Presentation f K) :
    ∃ M : ℕ, 0 < M ∧ ∀ n L : ℕ, ShortRows (s.coding.cell 0 L) (words A n)
      {x | s.fast n L x} M := by
  obtain ⟨C,big⟩ := exists_nat_gt (Metric.diam (univ : Set X))
  refine ⟨boxes K C,by unfold boxes; positivity,?_⟩
  intro n L x hx
  obtain ⟨U,card,_,all⟩ := spatial_cells s.coding L C x
  refine ⟨U,card,?_⟩
  intro y hy
  apply all
  intro i
  have bound := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
    (mem_univ (s.point (shift n x))) (mem_univ (s.point (shift n y)))
  have lt := (hx y hy).trans (mul_le_mul_of_nonneg_left
    (bound.trans big.le) (half_pos (period_pos L)).le)
  refine (s.upper x y i).trans (lt.trans ?_)
  nlinarith only [mul_nonneg (Nat.cast_nonneg C) (period_pos L).le]

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem row_information {L : ℕ → ℕ} {a ε : ℝ} (below : a < s.lyapunov p)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a) (he : 0 < ε) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      score p.law univ (s.coding.cell 0 (L n)) (words A n) x ≤ n*ε := by
  obtain ⟨M,pos,rows⟩ := s.prefix_rows
  obtain ⟨b,low,high⟩ := exists_between below
  have drift := Drift.point_lower (p.ergodic (b := 1) one_ne_zero)
    s.measurable_speed (s.integrable_speed d live sub p)
    (fun x => (s.speed_range d live sub x).2) high
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (bits (1/(2*d.maximum))/(b-a)))
  apply rows_eventual (X := fun n => s.coding.cell 0 (L n))
    (B := fun n => {x | s.fast n (L n) x}) (fun n => rows n (L n)) pos _ he
  filter_upwards [drift] with x hx
  filter_upwards [hx,coarse,large] with n speed up enough
  apply s.fast_prefix d live sub
  linarith only [speed,up,(div_le_iff₀ (sub_pos.mpr low)).mp enough]

end CutOverlaps.Phase.Presentation
