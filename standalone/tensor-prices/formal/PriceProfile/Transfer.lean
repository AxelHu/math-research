module

public import PriceProfile.Alternating

/-!
# Simultaneous transfer of selected positions

The assignment of legs to positions is postcomposed with one map.
Every leg moves at most one step, even if consecutive positions are
selected. An empty position makes the alternating sum zero. An existing
collision is preserved by every transfer. With full occupancy and
cyclic placement, only the two homogeneous transfers can survive.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Profile

open Finset Function

variable {ι σ : Type*} [DecidableEq ι]

def transfer (next : ι → ι) (A : Finset ι) : ι → ι :=
  fun i => if i ∈ A then next i else i

theorem transfer_collision {next : ι → ι} {A : Finset ι} {i : ι}
    (hi : i ∈ A) (hn : next i ∉ A) :
    transfer next A i = transfer next A (next i) := by
  simp [transfer,hi,hn]

variable [Fintype ι]

omit [Fintype ι] in
theorem transfer_empty (next : ι → ι) : transfer next ∅ = id := by
  funext i
  simp [transfer]

theorem transfer_full (next : ι → ι) : transfer next univ = next := by
  funext i
  simp [transfer]

/-- The signed response of a payoff to all simultaneous transfers. -/
def contrast (next : ι → ι) (g : (σ → ι) → ℝ) (pos : σ → ι) : ℝ :=
  alternating univ fun A => g (transfer next A ∘ pos)

theorem contrast_sub (next : ι → ι) (g h : (σ → ι) → ℝ) (pos : σ → ι) :
    contrast next g pos - contrast next h pos =
      contrast next (fun p => g p - h p) pos :=
  (alternating_sub univ (fun A => g (transfer next A ∘ pos))
    (fun A => h (transfer next A ∘ pos))).symm

theorem contrast_empty (next : ι → ι) (g : (σ → ι) → ℝ) {pos : σ → ι} {i : ι}
    (hi : ∀ j, pos j ≠ i) : contrast next g pos = 0 := by
  apply alternating_unused (mem_univ i)
  intro A
  apply congrArg g
  funext j
  simp [transfer,hi j]

theorem contrast_fewer [Fintype σ] (next : ι → ι) (g : (σ → ι) → ℝ) (pos : σ → ι)
    (hlt : Fintype.card σ < Fintype.card ι) : contrast next g pos = 0 := by
  have hn : ¬ Surjective pos := fun hs => hlt.not_ge (Fintype.card_le_of_surjective pos hs)
  unfold Surjective at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact contrast_empty next g hi

theorem contrast_collision (next : ι → ι) (g : (σ → ι) → ℝ) {pos : σ → ι}
    {i j : σ} (he : pos i = pos j) (hz : ∀ p, p i = p j → g p = 0) :
    contrast next g pos = 0 := by
  unfold contrast alternating
  refine sum_eq_zero fun A _ => ?_
  have hz' := hz (transfer next A ∘ pos) (congrArg (transfer next A) he)
  simp only [hz',mul_zero]

variable [Nonempty ι] {next : ι → ι}

/-- Each edge of the position cycle is realized by a pair of legs whose
coincidence kills the payoff. This includes all rotations of the original
cyclic placement. -/
theorem Cycle.contrast_eq (hc : Cycle next) (hm : Even (Fintype.card ι))
    (g : (σ → ι) → ℝ) (pos : σ → ι) (hshift : g (next ∘ pos) = g pos)
    (hp : ∀ i, ∃ j k, pos j = i ∧ pos k = next i ∧ ∀ p, p j = p k → g p = 0) :
    contrast next g pos = 2 * g pos := by
  unfold contrast
  rw [hc.double hm]
  · rw [transfer_empty,id_comp]
  · rw [transfer_full,transfer_empty,id_comp,hshift]
  intro A i hi hn
  obtain ⟨j,k,hj,hk,hz⟩ := hp i
  apply hz
  rw [comp_apply,comp_apply,hj,hk,transfer_collision hi hn]

theorem Cycle.contrast_full (hc : Cycle next) (hm : Even (Fintype.card ι))
    (g : (ι → ι) → ℝ) (hshift : g next = g id)
    (hz : ∀ p i, i ≠ next i → p i = p (next i) → g p = 0) :
    contrast next g id = 2 * g id := by
  unfold contrast
  refine (hc.double hm _ ?_ ?_).trans ?_
  · rw [transfer_full,transfer_empty,comp_id,comp_id,hshift]
  · intro A i hi hn
    have hne : i ≠ next i := fun h => hn (h ▸ hi)
    exact hz _ i hne (transfer_collision hi hn)
  rw [transfer_empty,comp_id]

end PhasePrices.Profile
