import CutOverlaps.HistoryVarClock
import CutOverlaps.HistoryVarSwap

/-! One quotient at a time. The eventual estimate and the common
guard pool may depend on the quotient. There is no union over lines. -/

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

namespace TypicalSource
variable (s : TypicalSource p) {G : Set Index}

def Paid (q : Frame A) (V : Submodule ℝ ℂ) (t : ℝ) (G : Set Index) (x : Index) : Prop :=
  ∃ k, ∃ tag : s.alpha x.2 → Message A (s.r.n x.2) k,
    Channels s.r (project q V) G (fun _ => x) (s.word x.2) tag ∧
    (t - finrank ℝ V) * (iid (s.law x.2)).chi (s.packet q x).factor ≤
      entropy (s.law x.2) univ (label (view q V ∘ s.word x.2)) (label tag)

theorem pay (real : q.real) (high : t < p.score q.factor q.b V) :
    ∃ G, ∀ᶠ x in late, s.Paid q V t G x := by
  obtain ⟨G,h,k,ctrl⟩ := s.r.separation (project q V)
  refine ⟨G,?_⟩
  let d := t - (finrank ℝ V:ℝ)
  by_cases pos : 0 < d
  · let R := p.rate (onQuotient q.factor q.b V)
    have room : d * p.chi q.factor < R := by
      rw [←lt_div_iff₀ (p.chi_pos real)]
      exact sub_lt_iff_lt_add'.mpr high
    let a := (R - d * p.chi q.factor) / (d+1)
    have hd : 0 < d+1 := by positivity
    have ha : 0 < a := div_pos (sub_pos.mpr room) hd
    have eq : d * (p.chi q.factor + a) = R - a := by
      have acc : a * (d+1) = R - d * p.chi q.factor := div_mul_cancel₀ _ hd.ne'
      linarith only [acc]
    filter_upwards [h,s.clock real ha,later (s.price_bound real V k ha)] with x hx mean bill
    obtain ⟨tag,c⟩ := messages ctrl hx (s.admitted _)
    refine ⟨k,tag,c,(mul_le_mul_of_nonneg_left mean pos.le).trans ?_⟩
    rw [←mul_assoc,eq]
    exact bill tag
  filter_upwards [h] with x hx
  obtain ⟨tag,c⟩ := messages ctrl hx (s.admitted _)
  have clock := (iid (s.law x.2)).chi_pos (frame_real (s.live_wrap x) real)
  exact ⟨k,tag,c,(mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt pos) clock.le).trans
    (entropy_nonneg _ MeasurableSet.univ _ _)⟩

theorem covers (real : q.real) (h : s.Paid q V t G x) :
    t ≤ (iid (s.law x.2)).score (s.packet q x).factor (s.packet q x).b V := by
  obtain ⟨k,tag,c,bill⟩ := h
  rw [Law.score,←sub_le_iff_le_add',le_div_iff₀
    ((iid (s.law x.2)).chi_pos (frame_real (s.live_wrap x) real))]
  exact bill.trans ((c.recover real (s.live_wrap x)).bound _)

end TypicalSource

end CutOverlaps.History.Sets.Variation
