import CutOverlaps.LagFibers

/-! Simultaneous deterministic control of the collision
costs in all the translated couplings. -/

noncomputable section
open Finset MobiusOverlaps.Cuts
namespace CutOverlaps.Lags.Profile

variable {A : Type*} {n K i : ℕ} (b : Profile A n) {J : Finset ℕ} {τ : A → ℝ}

def row (τ : A → ℝ) (x : Path A) (i : ℕ) (t : ℤ) :=
  b.weight (block i n x) (t - tick τ x i)

def pair (τ : A → ℝ) (x : Path A) (i j : ℕ) :=
  b.cost (block i n x) (block j n x) (tick τ x i) (tick τ x j)

theorem bound (S : Finset ℕ) (T : Finset ℤ) (τ : A → ℝ) (x : Path A)
    {L : ℝ} (pos : 0 < L) :
    score (b.row τ x) S T ≤ (T.card:ℝ)*L + ∑ i ∈ S, debt S n L (b.pair τ x) i :=
  score_bound S T pos (fun _ _ => b.nn _ _) (fun _ => b.translated _ _ _)
    (fun _ _ => b.product _ _ _ _ _)

theorem simultaneous (scale : Pace τ K) (late : ∀ j ∈ J, i+n ≤ j)
    (z : Path A × Path A) :
    ∑ j ∈ J, b.pair τ (aligned (i+n) j z) i j ≤ (K:ℝ)*n*n := by
  let c (j) := tick τ (aligned (i+n) j z) j
  have few (t) : (J.filter (fun j => c j = t)).card ≤ K := by
    refine multiplicity (z := z) (b := i+n) scale (fun j hj => late j (mem_filter.mp hj).1) ?_
    intro a ha b hb
    exact (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm
  refine le_trans ?_ (b.packed (block i n z.1) (block 0 n z.2) (tick τ z.1 i) c few)
  refine sum_le_sum ?_
  intro j hj
  rw [pair,old z j le_rfl,current z n (late j hj),tick,old_time τ z j (Nat.le_add_right _ _)]
  exact le_rfl

end CutOverlaps.Lags.Profile
