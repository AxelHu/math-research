import CutOverlaps.PairPeriodCollision
import CutOverlaps.PairPeriodSignal

/-! Strengthened periodic criterion. Each test requires only
arbitrarily late coincidences between two distinct lengths.
No fixed normalized reading is specified even for one tail. -/

noncomputable section
open Set Filter Topology Function
namespace CutOverlaps.Line.Period

variable {g P : ℝ → ℝ} {c : ℝ}

theorem tail_law (q : Linearizer g c) (hc : c ∈ segment)
    (G : Branch g) (T : Branch P) (moved : P c ≠ c) (no : ¬ Repeated g P c) :
    (∃ x, Points g P x) ∧
      (∀ x, Points g P x → Signature (series g P c x) (deriv g c)) ∧ ¬ Pairs g P c := by
  have slope := And.intro (abs_pos.mpr (G.smooth.nz _ hc)) (G.small _ hc)
  have law (x) (hx : Points g P x) :=
    signature slope (leading q hc G.forward G.smooth slope T.forward T.smooth moved hx no)
  obtain ⟨x,hx⟩ := points G.forward G.smooth T.forward T.smooth
  obtain ⟨D,_,_,_,_,_,strict,_⟩ := law x hx
  exact ⟨⟨x,hx⟩,law,late_unequal G T hx D strict⟩

theorem pairs_iff (q : Linearizer g c) (hc : c ∈ segment)
    (G : Branch g) (T : Branch P) (moved : P c ≠ c) :
    Pairs g P c ↔ Repeated g P c := by
  refine ⟨fun h => by_contra fun no => (tail_law q hc G T moved no).2.2 h,?_⟩
  exact repeated_pairs (G.smooth.nz _ hc)

variable {A : Type*} {f : A → ℝ → ℝ} {i j : A}

def tail (f : A → ℝ → ℝ) (j : A) (c : ℝ) (k : A) : ℝ → ℝ :=
  if f k c = c then f j ∘ f k else f k

theorem prescribed (sys : Interval f) (moves : f j c ≠ c) (k : A) :
    Branch (tail f j c k) ∧ tail f j c k c ≠ c := by
  by_cases fixed : f k c = c
  · rw [tail,if_pos fixed,comp_apply,fixed]
    exact ⟨(letter sys j).compose (letter sys k),moves⟩
  rw [tail,if_neg fixed]
  exact ⟨letter sys k,fixed⟩

theorem tests :
    Tests f i j c ↔ ∀ k, Repeated (f i) (tail f j c k) c := by
  constructor
  · intro h k
    by_cases eq : f k c = c
    · rw [tail,if_pos eq]
      exact (h k).2 eq
    rw [tail,if_neg eq]
    exact (h k).1 eq
  intro h k
  constructor
  · intro ne
    simpa only [tail,if_neg ne] using h k
  intro eq
  simpa only [tail,if_pos eq] using h k

variable [Fintype A] (sys : Interval f) (hc : c ∈ segment) (fixed : f i c = c)
    (moves : f j c ≠ c)

include sys hc fixed moves

theorem coincidence_iff :
    (∀ k, Pairs (f i) (tail f j c k) c) ↔ Nonempty (Chart f) := by
  rw [←periodic_iff sys hc fixed moves,tests]
  obtain ⟨q⟩ := sys.linearizer i hc fixed
  refine forall_congr' fun k => ?_
  obtain ⟨T,moved⟩ := prescribed sys moves k
  exact pairs_iff q hc (letter sys i) T moved

theorem failure (no : ¬ Nonempty (Chart f)) :
    ∃ k, let P := tail f j c k
         (∃ x, Points (f i) P x) ∧
         (∀ x, Points (f i) P x → Signature (series (f i) P c x) (deriv (f i) c)) ∧
         ¬ Pairs (f i) P c := by
  rw [←periodic_iff sys hc fixed moves,tests] at no
  obtain ⟨k,bad⟩ := not_forall.mp no
  obtain ⟨q⟩ := sys.linearizer i hc fixed
  obtain ⟨T,moved⟩ := prescribed sys moves k
  exact ⟨k,tail_law q hc (letter sys i) T moved bad⟩

end CutOverlaps.Line.Period
