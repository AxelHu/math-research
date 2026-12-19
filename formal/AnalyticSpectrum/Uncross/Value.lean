import AnalyticSpectrum.Uncross.Minimax

/-! Specialization of the minimax theorem to rank plus quotient minus cost.
A common upper bound only at the top element suffices. -/

noncomputable section

namespace AnalyticSpectrum.Uncross.Profile

variable {X : Type*} [Lattice X] [OrderTop X] {D : Dimension X} (P : Profile D)

theorem objective_bound {e : X → ℝ} {c M : ℝ} (hl : QuotientLoss D e)
    (htop : e ⊤ ≤ c + M) (x : X) : P.objective e c x ≤ (D.dim ⊤ : ℝ) + M := by
  have h : x ≤ (⊤ : X) := le_top
  have hd : (P.rank x : ℝ) + P.nullity x = D.dim x := by exact_mod_cast P.split x
  have hn : (0 : ℝ) ≤ P.nullity x := Nat.cast_nonneg _
  unfold objective
  linarith [hl h]

variable [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [OrderClosedTopology X] {J : Type*} [Nonempty J]

/-- The minimum over short flags is the supremum of the finite-mixture
minima. No optimizing mixture is assumed. In the geometric application
the quotient at top vanishes and costs are nonnegative, so M can be zero. -/
theorem quotient_minimax (hd : Continuous D.dim) (op : Operations X)
    (e : J → X → ℝ) (c : J → ℝ)
    (hr : LowerSemicontinuous (fun x => (P.rank x : ℝ)))
    (hr' : Submodular (fun x => (P.rank x : ℝ)))
    (he : ∀ i, LowerSemicontinuous (e i)) (he' : ∀ i, Submodular (e i))
    (ha : ∀ i, Antitone (e i)) (hl : ∀ i, QuotientLoss D (e i))
    {M : ℝ} (htop : ∀ i, e i ⊤ ≤ c i + M) :
    IsLeast (P.flagValues fun i => P.objective (e i) (c i))
        (sSup (mixedMinima fun i => P.objective (e i) (c i))) ∧
      sSup (mixedMinima fun i => P.objective (e i) (c i)) ≤ (P.rank ⊤ : ℝ) + M := by
  let F : J → X → ℝ := fun i => P.objective (e i) (c i)
  have hobj (i : J) : LowerSemicontinuous (F i) := by
    change LowerSemicontinuous (fun x => (P.rank x : ℝ) + e i x - c i)
    simp only [sub_eq_add_neg]
    exact (hr.add (he i)).add lowerSemicontinuous_const
  have hdim : Continuous (fun x => (D.dim x : ℝ)) :=
    (continuous_of_discreteTopology (f := fun n : ℕ => (n : ℝ))).comp hd
  have hc : Continuous D.score := hdim.pow 2
  constructor
  · exact P.attained_minimax hc op hobj
      (fun i => P.objective_test (c i) (ha i) (hl i) (hobj i))
      (fun i => P.objective_submodular (c i) hr' (he' i))
      (fun i => P.objective_compatible (c i) (ha i) (hl i))
      (fun i => P.objective_bound (hl i) (htop i))
  · apply csSup_le (mixedMinima_nonempty hobj)
    apply mixedMinima_bounded_at (g := F) (x := ⊤)
    intro i
    unfold F objective
    linarith [htop i]

end AnalyticSpectrum.Uncross.Profile
