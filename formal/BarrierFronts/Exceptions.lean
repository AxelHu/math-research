import BarrierFronts.Conditional

/-!
# From separated positions to at most countably many exceptions

The proof does not need continuity of the parameterized laws or
even a separability hypothesis on the order. Failed profiles at two
distinct parameters are disjoint up to a null set.
-/

namespace BarrierFronts

open Real MeasureTheory Set Filter Topology
open scoped Function

noncomputable section

/-- M is the larger of the two single-particle positions. A quarter
of the gap is enough for the uniform logarithmic errors. -/
theorem separated {c M N e y s g : ℝ}
    (hc : c ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (he : 0 ≤ e) (hd : 4*e ≤ M-N)
    (hleft : y ≤ M-2*e → c ≤ g)
    (hupper : s ≤ exp (-max (y-N) 0 + e))
    (hlower : exp (-max (y-M) 0 - e) ≤ g) :
    c*s ≤ g := by
  rcases le_total y (M-2*e) with h | h
  · exact (mul_le_of_le_one_right hc.1 hs.2).trans (hleft h)
  · apply (mul_le_of_le_one_left hs.1 hc.2).trans
    apply hupper.trans
    apply le_trans _ hlower
    rw [exp_le_exp]
    rcases le_total (y-M) 0 with hm | hm
    · rw [max_eq_right hm]
      linarith [le_max_left (y-N) (0:ℝ)]
    · rw [max_eq_left hm]
      linarith [le_max_left (y-N) (0:ℝ)]

def PositionedTrials (c x y : ℝ) : Prop :=
  ∃ (M N e : ℝ) (m : ℕ) (u s g : Fin m → ℝ),
    0 ≤ e ∧ 4*e ≤ M-N ∧
    (∀ i, s i ∈ Icc (0:ℝ) 1) ∧ (∀ i, g i ∈ Icc (0:ℝ) 1) ∧
    (∀ i, u i ≤ M-2*e → c ≤ g i) ∧
    (∀ i, s i ≤ exp (-max (u i-N) 0 + e)) ∧
    (∀ i, exp (-max (u i-M) 0 - e) ≤ g i) ∧
    x ≤ success Finset.univ s ∧ success Finset.univ g ≤ y

theorem PositionedTrials.reduce {c x y : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (hp : PositionedTrials c x y) : Trials c x y := by
  obtain ⟨M,N,e,m,u,s,g,he,hd,hs,hg,hl,h1,h2,hx,hy⟩ := hp
  exact ⟨m,s,g,hs,hg,fun i ↦ separated hc (hs i) he hd (hl i) (h1 i) (h2 i),hx,hy⟩

variable {Ω ι : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] [LinearOrder ι]

theorem countable_failures {S G : ι → Set Ω} (hs : ∀ c, MeasurableSet (S c))
    (hg : ∀ c, MeasurableSet (G c))
    (h : ∀ c d, c < d → ∀ᵐ z ∂μ, z ∈ S d → z ∈ G c) :
    {c | 0 < μ (S c \ G c)}.Countable := by
  let A := fun c ↦ S c \ G c
  have disj (c d : ι) (hcd : c < d) : AEDisjoint μ (A c) (A d) := by
    apply measure_mono_null _ (ae_iff.mp (h c d hcd))
    intro z hz
    exact fun he ↦ hz.1.2 (he hz.2.1)
  have hp : Pairwise (AEDisjoint μ on A) := by
    intro c d hcd
    rcases lt_or_gt_of_ne hcd with hlt | hgt
    · exact disj c d hlt
    · exact (disj d c hgt).symm
  exact Measure.countable_meas_pos_of_disjoint_iUnion₀
    (fun i ↦ ((hs i).diff (hg i)).nullMeasurableSet) hp

/-- A deterministic countable exceptional set given the conditional
product bounds on the realized histories and two separated one-particle
estimates. The histories may have an unbounded number of particles. -/
theorem countable_from_positions (ℱ : Filtration ℕ m) (hℱ : (⨆ n, ℱ n) = m)
    {S G : ι → Set Ω} (hs : ∀ c, MeasurableSet (S c))
    (hg : ∀ c, MeasurableSet (G c))
    (h : ∀ b d, b < d → ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂μ, PositionedTrials c
        (probabilityGiven μ ℱ (S d) n z) (probabilityGiven μ ℱ (G b) n z)) :
    {b | 0 < μ (S b \ G b)}.Countable := by
  apply countable_failures hs hg
  intro b d hbd
  obtain ⟨c,hc,hc',hr⟩ := h b d hbd
  apply conditional_inclusion ℱ hℱ (hs d) (hg b) hc hc'
  exact hr.mono fun _ h' ↦ h'.mono fun _ h'' ↦ h''.reduce ⟨hc.le,hc'⟩

end

end BarrierFronts
