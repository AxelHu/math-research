import CutOverlaps.LetterProfile

/-! Each letter sees a translate of a past whose length has
increased, so one near minimizer at the low resolution works
for all letters simultaneously. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Grid
open Components Cells

def low (N : ℕ) := (2:ℕ)^N / 8
def mid (N : ℕ) := (2:ℕ)^N / 4
def fine (N : ℕ) := ((2:ℕ)^N)^6
def highLevel (N : ℕ) := ((2:ℕ)^N)^7

theorem mid_le_fine (N : ℕ) : mid N ≤ fine N :=
  (Nat.div_le_self _ _).trans
    (le_self_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide))

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

theorem history_sees (m i : ℕ) : (history A m i).refines (words A i) := by
  simpa only [Nat.add_zero] using (history_reads (A := A) m i 0).trans (fst _ _)

theorem continuation_refines (b : ℕ) {h j : ℕ} (le : h ≤ j) :
    (continuation A b j).refines (continuation A b h) := by
  intro x y eq
  change block b j y = block b j x at eq
  change block b h y = block b h x
  funext i
  exact congrFun eq ⟨i.val,i.isLt.trans_le le⟩

namespace Scales

variable (g : Scales A) (p : Process A)

theorem letter_cost (m i j : ℕ) :
    entropy p.law univ (moved (letter A) i)
      ((history A m i).pair (moved (g.atLevel j) i)) = g.cost p j (m+i) := by
  rw [history_time]
  exact pull_entropy (shift_preserving p i) (letter A) ((past A (m+i)).pair (g.atLevel j))

theorem uniform (N : ℕ) (K : ℝ) (hK : 0 ≤ K) : ∃ m, ∀ i : ℕ,
    entropy p.law univ (moved (letter A) i)
      ((history A m i).pair (moved (g.atLevel (low N)) i)) -
    entropy p.law univ (moved (letter A) i)
      ((history A m i).pair (moved (g.atLevel (highLevel N)) i)) ≤
    drop (g.profile p K hK) N + 1/((N:ℝ)+1) := by
  obtain ⟨m,hm⟩ := g.almost p (low N) (by positivity : 0 < 1/((N:ℝ)+1))
  refine ⟨m,fun i => ?_⟩
  rw [g.letter_cost,g.letter_cost]
  change _ ≤ (g.price p (low N) - g.terminal p) -
    (g.price p (highLevel N) - g.terminal p) + _
  linarith only [hm (m+i) (Nat.le_add_right _ _),g.price_le p (highLevel N) (m+i)]

def loss (N i : ℕ) :=
  entropy p.law univ (moved (g.atLevel (low N)) i) ((words A i).pair (g.atLevel (mid N))) +
    entropy p.law univ (g.atLevel (fine N))
      ((words A i).pair (moved (g.atLevel (highLevel N)) i))

theorem history_loss (m N i : ℕ) :
    entropy p.law univ (moved (g.atLevel (low N)) i)
      ((history A m i).pair (g.atLevel (mid N))) +
    entropy p.law univ (g.atLevel (fine N))
      ((history A m i).pair (moved (g.atLevel (highLevel N)) i)) ≤
      g.loss p N i :=
  add_le_add (entropy_mono _ MeasurableSet.univ _
    (((fst _ _).trans (history_sees m i)).pair (snd _ _)))
    (entropy_mono _ MeasurableSet.univ _ (((fst _ _).trans (history_sees m i)).pair (snd _ _)))

end Scales
end CutOverlaps.Grid
