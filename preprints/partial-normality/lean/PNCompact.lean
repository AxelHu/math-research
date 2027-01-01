import PNExceptional

/-! # Uniform finite tests outside the rare set, stable under perturbations -/

noncomputable section
open Finset
open scoped Classical

namespace Normality

variable {X : Type*} [MetricSpace X] [CompactSpace X]

def useful (H : ℕ → X → ℝ) (e : ℝ) (n : ℕ) : Set X :=
  interior {x | ∀ y, dist x y < 1/((n:ℝ)+1) → ∃ j ≤ n, H j y < e}

omit [CompactSpace X] in
theorem useful_mono (H : ℕ → X → ℝ) (e : ℝ) :
    Monotone (useful H e) := by
  intro i j hij
  apply interior_mono
  intro x hx y hy
  have hm : 1 / ((j:ℝ)+1) ≤ 1 / ((i:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast hij) 1
  obtain ⟨k,hk,h'⟩ := hx y (hy.trans_le hm)
  exact ⟨k,le_trans hk hij,h'⟩

omit [CompactSpace X] in
theorem useful_cover (H : ℕ → X → ℝ) (hc : ∀ j, Continuous (H j))
    {x : X} {e : ℝ} (j : ℕ) (h : H j x < e) :
    x ∈ ⋃ n, useful H e n := by
  have ho : IsOpen {y | H j y < e} := isOpen_lt (hc j) continuous_const
  obtain ⟨r,hr,hin⟩ := Metric.isOpen_iff.mp ho x h
  obtain ⟨i,hi⟩ := exists_nat_one_div_lt (half_pos hr)
  apply Set.mem_iUnion.mpr
  refine ⟨max i j, mem_interior_iff_mem_nhds.mpr ?_⟩
  apply Filter.mem_of_superset (Metric.ball_mem_nhds x (half_pos hr))
  intro z hz y hy
  have hm : 1 / ((↑(max i j):ℝ)+1) ≤ 1 / ((i:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (by exact_mod_cast le_max_left i j) 1
  refine ⟨j, le_max_right _ _, hin (Metric.mem_ball.mpr ?_)⟩
  linarith [Metric.mem_ball.mp hz,dist_triangle_left y x z]

/-- A positive proportion of large correlations cannot be hidden in
arbitrarily small neighborhoods of countably many points. -/
theorem rare (z : ℕ → X) (hz : separated z)
    (H : ℕ → X → ℝ) (hc : ∀ j, Continuous (H j))
    (y : ℕ → X) {e : ℝ} (he : 0 < e)
    (hbad : ∀ x, (∀ k, e ≤ H k x) → x ∈ Set.range y) :
    ∃ (K C : ℕ) (r : ℝ), 0 < r ∧ ∀ N : ℕ, ∃ s : Finset ℕ,
      (s.card : ℝ) ≤ e * N + C ∧
      ∀ i < N, i ∉ s → ∀ w, dist (z i) w < r → ∃ j ≤ K, H j w < e := by
  let F : Set X := ⋂ k, {x | e ≤ H k x}
  have closed : IsClosed F := isClosed_iInter (fun j => isClosed_le continuous_const (hc j))
  have sub : F ⊆ Set.range y := fun x hx => hbad x (Set.mem_iInter.mp hx)
  obtain ⟨U,hU,hF,C,hC⟩ := exceptional z hz closed.isCompact y sub he
  have cover : Uᶜ ⊆ ⋃ n, useful H e n := by
    intro x hx
    have miss : ¬ ∀ k, e ≤ H k x := fun hh =>
      hx (hF (Set.mem_iInter.mpr hh))
    obtain ⟨j,hj⟩ := not_forall.mp miss
    exact useful_cover H hc j (lt_of_not_ge hj)
  obtain ⟨K,hK⟩ := hU.isClosed_compl.isCompact.elim_directed_cover (useful H e)
    (fun _ => isOpen_interior) cover (useful_mono H e).directed_le
  refine ⟨K,C,1/((K:ℝ)+1), by positivity, fun N =>
    ⟨visits z N U, hC N, fun i hi hs => ?_⟩⟩
  have hi' : z i ∈ Uᶜ := fun h => hs (mem_filter.mpr ⟨mem_range.mpr hi,h⟩)
  exact interior_subset (hK hi')

end Normality
