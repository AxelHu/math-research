import CutOverlaps.PointList

/-! Two one-sided pointwise inequalities on grids whose
precision is prescribed in terms of the word length. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells Information

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

omit [CompactSpace I] [Nonempty A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem surprise_identity (n L : ℕ) (x : Path A) :
    s.surprise p L x = information p n x - bill p (s.coding.cell 0 L) n x +
      score p.law univ (s.coding.cell 0 L) (words A n) x := by
  rw [←word_score,surprise,bill]
  simp only [score,pair_trivial,Cells.pair_comm (words A n)]
  ring

include d live sub in
theorem fine_slope {L : ℕ → ℕ} {a t : ℝ} (above : s.lyapunov p < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n) (lt : t < s.projectionEntropy p) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, n*t ≤ s.surprise p (L n) x := by
  let ε := (s.projectionEntropy p-t)/2
  have he : 0 < ε := half_pos (sub_pos.mpr lt)
  have low := source_lower p (sub_lt_self (sourceRate p) he)
  have up := s.hidden_upper d live sub p above fine (lt_add_of_pos_right _ he)
  have eq : s.projectionEntropy p = sourceRate p - hiddenRate p (s.observed s.on_core) :=
    (s.history_identity s.on_core (injective_inner r) p).symm
  filter_upwards [low,up,ae_all_iff.mpr (fun n =>
    score_nonnegative p.law (s.coding.cell 0 (L n)) (words A n))] with x hl hu nn
  filter_upwards [hl,hu] with n hn hm
  rw [s.surprise_identity p n]
  have e := congrArg ((n:ℝ) * ·) eq
  unfold ε at hn hm
  linarith only [hn,hm,nn n,e]

include d live sub in
theorem coarse_slope {L : ℕ → ℕ} {a t : ℝ} (below : a < s.lyapunov p)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a) (gt : s.projectionEntropy p < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, s.surprise p (L n) x ≤ n*t := by
  let ε := (t-s.projectionEntropy p)/3
  have he : 0 < ε := div_pos (sub_pos.mpr gt) (by norm_num)
  have high := source_upper p (lt_add_of_pos_right (sourceRate p) he)
  have low := s.hidden_lower p L (sub_lt_self _ he)
  have eq : s.projectionEntropy p = sourceRate p - hiddenRate p (s.observed s.on_core) :=
    (s.history_identity s.on_core (injective_inner r) p).symm
  filter_upwards [high,low,s.row_information d live sub p below coarse he] with x hh hl hr
  filter_upwards [hh,hl,hr] with n hn hm hc
  rw [s.surprise_identity p n]
  have e := congrArg ((n:ℝ) * ·) eq
  unfold ε at hn hm hc
  linarith only [hn,hm,hc,e]

end CutOverlaps.Phase.Presentation
