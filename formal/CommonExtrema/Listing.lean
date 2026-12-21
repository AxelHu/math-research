import CommonExtrema.Closing
import CommonStates.TwoCut
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Enumerating the true cells

The reading of the common variable need not come with an ordering.
Sorting the masses supplies one without changing either probability law.
-/

open MeasureTheory CommonStates Set
noncomputable section

namespace CommonExtrema

universe u v
variable {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]

structure Listing (e : Experiment Ω S) (n : ℕ) where
  state : ℕ → S
  inj : ∀ i < n+1, ∀ j < n+1, state i = state j → i = j
  onto : ∀ a, ∃ i < n+1, state i = a
  sorted : ∀ i < n+1, ∀ j < i, e.mass (state j) ≤ e.mass (state i)

namespace Listing

def ofCard (e : Experiment Ω S) [Fintype S] {n : ℕ}
    (hc : Fintype.card S = n+1) : Listing e n := by
  let a := (Fintype.equivFinOfCardEq hc).symm
  let f := e.mass ∘ a
  let u := (Tuple.sort f).trans a
  let s : ℕ → S := fun i => if h : i < n+1 then u ⟨i, h⟩ else u 0
  have hs (i : ℕ) (hi : i < n+1) : s i = u ⟨i, hi⟩ := dif_pos hi
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i hi j hj heq
    rw [hs i hi, hs j hj] at heq
    exact congrArg Fin.val (u.injective heq)
  · intro b
    obtain ⟨i, hi⟩ := u.surjective b
    exact ⟨i.val, i.isLt, (hs _ i.isLt).trans hi⟩
  · intro i hi j hj
    rw [hs i hi, hs j (hj.trans hi)]
    exact Tuple.monotone_sort f (show (⟨j, hj.trans hi⟩ : Fin (n+1)) ≤ ⟨i,hi⟩ from hj.le)

variable {e : Experiment Ω S} {n : ℕ} (L : Listing e n)

def y : ℕ → ℝ := fun i => e.mass (L.state i)

def cells (k : ℕ) : Set Ω := ⋃ i ∈ Finset.range k, e.cell (L.state i)

theorem cells_disjoint {k : ℕ} (hk : k ≤ n+1) :
    (↑(Finset.range k) : Set ℕ).PairwiseDisjoint (fun i => e.cell (L.state i)) := by
  intro i hi j hj hij
  apply e.cell_disjoint
  exact fun he => hij (L.inj i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk) j
    (lt_of_lt_of_le (Finset.mem_range.mp hj) hk) he)

theorem cells_mono {k l : ℕ} (hkl : k ≤ l) : L.cells k ⊆ L.cells l := by
  intro x hx
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨i, Finset.range_mono hkl hi, hi'⟩

theorem cells_full : L.cells (n+1) =ᵐ[e.p] (univ : Set Ω) := by
  filter_upwards [e.agree] with x hx
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  obtain ⟨i, hi, he⟩ := L.onto (e.left x)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr hi, e.mem_cell.mpr
    ⟨he.symm, hx.symm.trans he.symm⟩⟩

theorem y_nonneg (i : ℕ) : 0 ≤ L.y i := e.mass_nonneg _

variable [MeasurableSingletonClass S]

theorem cells_measurable (k : ℕ) : MeasurableSet (L.cells k) :=
  MeasurableSet.biUnion (Finset.countable_toSet _) (fun _ _ => e.measurable_cell _)

theorem p_cells {k : ℕ} (hk : k ≤ n+1) : e.p.real (L.cells k) = total L.y k := by
  unfold cells
  rw [measureReal_biUnion_finset (L.cells_disjoint hk) (fun _ _ => e.measurable_cell _)]
  exact Finset.sum_congr rfl (fun i _ => e.mass_cell_p (L.state i))

theorem q_cells {k : ℕ} (hk : k ≤ n+1) : e.q.real (L.cells k) = area L.y k := by
  unfold cells
  rw [measureReal_biUnion_finset (L.cells_disjoint hk) (fun _ _ => e.measurable_cell _)]
  exact Finset.sum_congr rfl (fun i _ => e.mass_cell_q (L.state i))

theorem total_full : total L.y (n+1) = 1 := by
  rw [← L.p_cells le_rfl, measureReal_congr L.cells_full, probReal_univ]

theorem root_mass : L.y n = 1 - total L.y n := by
  have h := L.total_full
  rw [total_succ] at h
  linarith

theorem q_outside : e.q.real (L.cells (n+1))ᶜ = mismatch L.y n := by
  rw [measureReal_compl (L.cells_measurable _), probReal_univ, L.q_cells le_rfl,
    area_succ, L.root_mass, mismatch]
  ring

theorem p_outside : e.p.real (L.cells (n+1))ᶜ = 0 := by
  rw [measureReal_compl (L.cells_measurable _), probReal_univ, L.p_cells le_rfl,
    L.total_full, sub_self]

theorem max_mass : area L.y (n+1) ≤ L.y n := by
  have h : area L.y (n+1) ≤ total L.y (n+1) * L.y n := by
    unfold total area
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum ?_
    intro i hi
    have hle : L.y i ≤ L.y n := by
      rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).eq_or_lt with h | h
      · rw [h]
      · exact L.sorted n (Nat.lt_succ_self _) i h
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hle (L.y_nonneg _)
  rwa [L.total_full, one_mul] at h

end Listing

end CommonExtrema
