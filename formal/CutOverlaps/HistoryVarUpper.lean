import CutOverlaps.HistoryVarPaid

/-! First take an alphabet that pays for the full maps and identify
its obstruction. Only then choose another alphabet which also pays for
that particular quotient. Arbitrary Bernoulli mixtures of the two pay
for the full maps. Their common low line yields a contradiction. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open Dictionary
variable {p : Law A} {r : Schedule A} {x : Index} {k : ℕ} {ε t : ℝ}

variable {K : Set ℂ}

theorem Region.obstruction (c : Region q K) (real : q.real)
    (low : dimH K < ENNReal.ofReal t) (s : TypicalSource p)
    (high : ∀ V, t < p.score q.factor q.b V) : False := by
  have cap : t ≤ 2 := (high ⊤).le.trans_eq (p.score_plane _ _)
  obtain ⟨G,bot⟩ := s.pay real (high ⊥)
  obtain ⟨x,_,tag,here,left⟩ := bot.exists
  obtain ⟨V,hV⟩ := (c.frame (s.live_wrap x)).iid_upper
    (frame_real (s.live_wrap x) real) (s.law x.2)
  have first : (iid (s.law x.2)).score (s.packet q x).factor (s.packet q x).b V < t :=
    lt_of_not_ge fun ge => (hV.trans_lt low).not_ge (ENNReal.ofReal_le_ofReal ge)
  obtain ⟨_,line⟩ := s.pay real (high V)
  obtain ⟨y,⟨_,tag',there,right⟩,paid⟩ := (bot.and line).exists
  simp only [finrank_bot,Nat.cast_zero,sub_zero] at left right
  have last := swap c real cap low here there (s.live_wrap x) (s.live_wrap y)
    (μ := s.law x.2) (ν := s.law y.2) left right first
  exact last.not_ge (s.covers real paid)

theorem Region.ergodic_upper (c : Region q K) (real : q.real)
    (p : Law A) (erg : Ergodic (shift 1) p.μ) :
    ∃ V, ENNReal.ofReal (p.score q.factor q.b V) ≤ dimH K := by
  obtain ⟨V,h⟩ := Law.least q.b (p.chi_pos real)
  refine ⟨V,?_⟩
  by_contra! bad
  have fin : dimH K ≠ ⊤ := ne_of_lt (bad.trans ENNReal.ofReal_lt_top)
  have pos := ENNReal.ofReal_pos.mp (bot_le.trans_lt bad)
  have gap : (dimH K).toReal < p.score q.factor q.b V :=
    (ENNReal.ofReal_lt_ofReal_iff pos).mp ((ENNReal.ofReal_toReal fin).trans_lt bad)
  obtain ⟨t,lo,hi⟩ := exists_between gap
  have low : dimH K < ENNReal.ofReal t :=
    (ENNReal.ofReal_toReal fin).symm.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt lo)).mpr lo)
  obtain ⟨s⟩ := from_ergodic p erg
  exact c.obstruction real low s (fun W => hi.trans_le (h W))

end CutOverlaps.History.Sets.Variation
