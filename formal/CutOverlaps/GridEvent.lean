import CutOverlaps.SliceRounding

/-! Uniform local lower estimates for the grid information.
No regularity, invariance, or lower mass bound on the event
is needed. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Phase.Presentation
open Components Angles Cells

variable {A 𝕜 K : Type*} [MeasurableSpace A] [RCLike 𝕜]
    {g : A → 𝕜 → 𝕜} {I J Z : Set 𝕜} {r : RegularSystem g I J}
    (s : Presentation r.inner K) [CompactSpace I] [Fintype A] [Nonempty A]
    [MeasurableSingletonClass A] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [Fintype K]
    (d : Distortion.Data g Z) (live : Z.Nonempty) (sub : Z ⊆ I) (p : Process A)

include d live sub in
theorem local_grid_lower {t δ : ℝ} (target : t < s.ratio p) (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ B : Set (Path A), MeasurableSet B →
      p.law.real B * (t*L) ≤ (∫ x in B, s.surprise p L x ∂p.law) + 2*δ*L := by
  by_cases ht : t < 0
  · refine Eventually.of_forall fun L B _ => ?_
    have nn : 0 ≤ ∫ x in B, s.surprise p L x ∂p.law := by
      refine integral_nonneg fun x => ?_
      rw [surprise,one_score]
      apply bits_nonneg measureReal_nonneg
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ht.le (Nat.cast_nonneg _))).trans
      (add_nonneg nn (by positivity))
  have pos := s.lyapunov_positive d live sub p
  obtain ⟨a,c,above,first,last⟩ := ProfileArithmetic.slopes pos
    (show t < s.projectionEntropy p / s.lyapunov p from target)
  have large := pos.trans above
  obtain ⟨m,hm,price⟩ := ProfileArithmetic.small_charge p large hd
  obtain ⟨C,M,all⟩ := s.local_block d live sub p above hm
  filter_upwards [ProfileArithmetic.chunks large (not_lt.mp ht) first hm C,
    ProfileArithmetic.spread_charge p hd price C M] with L ready cost
  obtain ⟨k,pay,bound⟩ := ready
  intro B mB
  have le := bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left last.le (Nat.cast_nonneg m)) (Nat.cast_nonneg k))
  refine (mul_le_mul_of_nonneg_left le measureReal_nonneg).trans ((all k L pay B mB).trans ?_)
  rw [add_assoc]
  exact add_le_add le_rfl (cost k pay)

include d live sub in
theorem event_estimate {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ B : Set (Path A), MeasurableSet B →
      p.law.real B * (s.ratio p * L) ≤
        (∫ x in B, s.surprise p L x ∂p.law) + 3*δ*L := by
  filter_upwards [s.local_grid_lower d live sub p (sub_lt_self (s.ratio p) hd) hd] with L lower
  intro B mB
  have prob := measureReal_mono (μ := p.law) (subset_univ B)
  rw [probReal_univ] at prob
  linarith only [lower B mB,mul_le_mul_of_nonneg_right prob
    (mul_nonneg hd.le (Nat.cast_nonneg L))]

end CutOverlaps.Phase.Presentation
