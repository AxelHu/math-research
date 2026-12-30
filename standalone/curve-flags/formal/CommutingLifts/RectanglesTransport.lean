module
public import CommutingLifts.RectanglesOptimizer
public import CommutingLifts.RectanglesDominance

/-!
# The transport minimum and ordered prefixes for arbitrary margins
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Rectangles

open Finset

variable {r c : ℕ}

def feasible (x : Fin r → ℤ) (y : Fin c → ℤ) (M : Table r c) : Prop :=
  positive M ∧ row M = x ∧ col M = y

def minimizing (x : Fin r → ℤ) (y : Fin c → ℤ) (M : Table r c) : Prop :=
  feasible x y M ∧ ∀ N, feasible x y N → cost2 M ≤ cost2 N

theorem table_exists (x : Fin r → ℤ) (y : Fin c → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (ha : Antitone x)
    (h : (∑ i, x i) = ∑ j, y j) : ∃ M, feasible x y M := by
  cases r with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => le_rfl, funext (fun i => Fin.elim0 i), ?_⟩
    funext j
    have he : ∑ k, y k = 0 := by simpa using h.symm
    have hl := single_le_sum (f := y) (fun k _ => hy k) (mem_univ j)
    rw [he] at hl
    simpa [col] using (le_antisymm (hy j) hl)
  | succ r =>
    let M : Table (r+1) c := fun i j => if i = 0 then y j else 0
    have hm : positive M := by
      intro i j
      unfold M
      split
      · exact hy j
      · exact le_rfl
    have hc : col M = y := by
      funext j
      simp [col, M]
    have hd : dominates (row M) x := by
      refine ⟨by rw [total, hc, h], ?_⟩
      intro t
      cases t with
      | zero => simp [headSum]
      | succ t =>
        have first : ∑ i ∈ univ.filter (fun i : Fin (r+1) => i.val < t+1), x i ≤
            ∑ i, x i := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          exact fun i _ _ => hx i
        have hr : row M = fun i => if i = 0 then ∑ j, y j else 0 := by
          funext i
          by_cases hi : i = 0 <;> simp [row, M, hi]
        unfold headSum
        rw [hr, sum_ite_eq']
        simpa [h] using first
    obtain ⟨A, hp, hr, hc', _⟩ := realize_dominated M hm ha hd
    exact ⟨A, hp, hr, hc'.trans hc⟩

theorem optimal_table (x : Fin r → ℤ) (y : Fin c → ℤ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (ha : Antitone x)
    (h : (∑ i, x i) = ∑ j, y j) :
    ∃ A, minimizing x y A ∧ ∀ t, Antitone (front A t) := by
  obtain ⟨M, hp, hr, hc⟩ := table_exists x y hx hy ha h
  obtain ⟨A, hp', hr', hc', hmin, hfront⟩ := optimal_prefixes M hp (hr ▸ ha)
  refine ⟨A, ⟨⟨hp', hr'.trans hr, hc'.trans hc⟩, ?_⟩, hfront⟩
  intro B hb
  exact hmin B hb.1 (hb.2.1.trans hr.symm) (hb.2.2.trans hc.symm)

theorem monotone_cost {x x' : Fin r → ℤ} {y : Fin c → ℤ}
    {M A : Table r c} (hm : minimizing x y M) (ha : minimizing x' y A)
    (hs : Antitone x') (hd : dominates x x') : cost2 A ≤ cost2 M := by
  have h : dominates (row M) x' := by rw [hm.1.2.1]; exact hd
  obtain ⟨B, hp, hr, hc, hcost⟩ := realize_dominated M hm.1.1 hs h
  exact (ha.2 B ⟨hp, hr, hc.trans hm.1.2.2⟩).trans hcost

end Rectangles

end
end CommutingLifts
