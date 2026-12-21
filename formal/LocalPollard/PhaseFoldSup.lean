import LocalPollard.PhaseFoldScores

/-! The two optima are exact finite-dimensional suprema for each physical mesh. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

open ArcReal

variable {n : ℕ} {h r θ s : ℝ}

private theorem sandwich_sup {R : Set ℝ} {test : ℝ → ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) (hh : 0 < h)
    (hu : BddAbove (centered θ r h test))
    (hs : centered θ r h test ⊆ R ∧ R ⊆ envelope θ r h test) :
    BddAbove R ∧ sSup R = sSup (centered θ r h test) := by
  have hz : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hn : (centered θ r h test).Nonempty := ⟨_,0,hz,0,hz,0,hz,rfl⟩
  have hf : sSup (centered θ r h test) ∈ upperBounds R := by
    intro s hmem
    obtain ⟨t,ht,hle⟩ := envelope_compress hθ hr hh (hs.2 hmem)
    exact hle.trans (le_csSup hu ht)
  exact ⟨⟨_,hf⟩,le_antisymm (csSup_le (hn.mono hs.1) hf) (csSup_le_csSup ⟨_,hf⟩ hn hs.1)⟩

theorem exact_sup (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hn : 0 < (n : ℝ)) (he : (n+θ)*h = 1) :
    BddAbove (exactScores h) ∧ sSup (exactScores h) = sSup (cubeScores (exactRatio θ h)) := by
  have hu : BddAbove (centered θ h h id) := by
    refine ⟨periodValue θ + 5*h/4,?_⟩
    rintro _ ⟨p,hp,q,hq,a,ha,rfl⟩
    exact exactRatio_le hθ hh hp hq ha
  exact sandwich_sup hθ ⟨hh.1.le,hh.2⟩ hh.1 hu (exact_sandwich hθ hh hn he)

theorem short_sup (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (he : (n : ℝ)*h = 1) :
    BddAbove (shortScores n θ h) ∧
      sSup (shortScores n θ h) = sSup (cubeScores (shortRatio θ h)) := by
  have hr := (shortPeriod_bounds hθ ⟨hh.1.le,hh.2⟩).1
  have hu : BddAbove (centered θ (shortPeriod θ h) h (PeriodicScore.window θ h)) := by
    refine ⟨shortValue θ + 7*h/4,?_⟩
    rintro _ ⟨p,hp,q,hq,a,ha,rfl⟩
    exact shortRatio_le hθ hh hp hq ha
  exact sandwich_sup hθ hr hh.1 hu (short_sandwich hθ hh he)

theorem exact_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hn : 0 < (n : ℝ)) (he : (n+θ)*h = 1) :
    sSup (exactScores h) ∈ Icc (periodValue θ-3*h/2) (periodValue θ+5*h/4) := by
  rw [(exact_sup hθ hh hn he).2]
  exact exact_sup_bounds hθ hh

theorem short_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (he : (n : ℝ)*h = 1) :
    sSup (shortScores n θ h) ∈ Icc (shortValue θ-25*h/16) (shortValue θ+7*h/4) := by
  rw [(short_sup hθ hh he).2]
  exact short_sup_bounds hθ hh

theorem exact_score_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hn : 0 < (n : ℝ)) (he : (n+θ)*h = 1) (hs : s ∈ exactScores h) :
    s ≤ periodValue θ + 5*h/4 :=
  (le_csSup (exact_sup hθ hh hn he).1 hs).trans (exact_bounds hθ hh hn he).2

theorem short_score_le (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (he : (n : ℝ)*h = 1) (hs : s ∈ shortScores n θ h) :
    s ≤ shortValue θ + 7*h/4 :=
  (le_csSup (short_sup hθ hh he).1 hs).trans (short_bounds hθ hh he).2

end LocalPollard.PhaseFold
