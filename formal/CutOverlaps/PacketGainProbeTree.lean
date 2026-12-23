import CutOverlaps.PacketGainProbeLayout

/-! The same observation is used at every node of the tree.
The total additive error is at most the number of candidates
times overhead δ times the mass of the root, regardless of depth. -/

noncomputable section
open MeasureTheory Set CutOverlaps
namespace DistinctPressure.PacketGain.Probe
open Cells Decision

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {P V O F : Cells Ω} {A D E : Set Ω} {β δ ε : ℝ}

open CutOverlaps.Components

variable {I M : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace M]
    {code : Ω → I} {x : I → M} {R : Set Ω}


theorem Small.charge (s : Small β δ ε) : 0 ≤ overhead δ :=
  overhead_nonneg s.floor.le (by linarith only [s.little])

theorem Layout.bound (l : Layout μ P V O R code x β δ) (s : Small β δ ε)
    (mR : MeasurableSet R) (st : Stable P R) :
    (1-ε) * entropy μ R V (blank Ω) ≤
      entropy μ R O (blank Ω) - entropy μ R O P +
        (Fintype.card I:ℝ) * overhead δ * μ.real R := by
  suffices step : ∀ n : ℕ, ∀ D ⊆ R, MeasurableSet D → Stable P D →
      (code '' D).ncard ≤ n →
      (1-ε) * entropy μ D V (blank Ω) ≤
        entropy μ D O (blank Ω) - entropy μ D O P + n * overhead δ * μ.real D by
    refine step _ R Subset.rfl mR st ?_
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (code '' R)
  intro n
  induction n with
  | zero =>
    intro D sub mD stable hn
    have nil : D = ∅ := by
      have e := (Set.ncard_eq_zero (Set.toFinite (code '' D))).mp (Nat.eq_zero_of_le_zero hn)
      exact image_eq_empty.mp e
    subst D
    simp [entropy]
  | succ n ih =>
    intro D sub mD stable hn
    by_cases solved : Solved μ V D
    · rw [solved.zero mD,mul_zero]
      have blankKnown : P.refines (blank Ω) :=
        fun y => by rw [blank_at]; exact subset_univ _
      exact add_nonneg (sub_nonneg.mpr (entropy_mono μ mD O blankKnown))
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) s.charge) measureReal_nonneg)
    obtain ⟨A,mA,known,⟨t⟩,cl,cr⟩ := l.split s.floor.le sub mD stable solved
    have prior := balance μ D (flag A mA) (blank Ω) V
    rw [pair_unit,pair_unit] at prior
    have rem := entropy_nonneg μ mD (flag A mA) V
    have split (X : Cells Ω) : entropy μ D X (flag A mA) =
        entropy μ (D ∩ A) X (blank Ω) + entropy μ (D ∩ Aᶜ) X (blank Ω) := by
      rw [←flag_on μ mD mA,pair_unit]
    have total : entropy μ D V (blank Ω) ≤
        entropy μ D (flag A mA) (blank Ω) +
          entropy μ (D ∩ A) V (blank Ω) + entropy μ (D ∩ Aᶜ) V (blank Ω) := by
      rw [split] at prior
      linarith only [prior,rem]
    have bound := mul_le_mul_of_nonneg_left total (sub_nonneg.mpr s.bound)
    have test := t.split s mD mA
    rw [split] at test
    have left := ih _ (inter_subset_left.trans sub) (mD.inter mA) (stable.left known)
      (by omega)
    have right := ih _ (inter_subset_left.trans sub) (mD.inter mA.compl) (stable.right known)
      (by omega)
    have seen := flag_on μ mD mA O P
    rw [absorbed known] at seen
    have row := congrArg (fun b : ℝ => (n:ℝ)*overhead δ*b) (cut_mass μ mD mA)
    rw [seen,Nat.cast_succ]
    linarith only [test,bound,left,right,row]

end DistinctPressure.PacketGain.Probe
