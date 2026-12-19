import JointCap.GridScaleData
import Mathlib.Topology.Semicontinuity.Defs

/-! Near a fixed observation, every remaining edge was already present
there. A single neighborhood works for all charges and orders. -/

noncomputable section

open Real Filter Topology

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {a : Family V} {b : ℝ → Family V}
  {R n : ℝ} {P Q : V →L[ℝ] Y}

theorem nearby_edges (a : Family V) (P : V →L[ℝ] Y) (R n : ℝ) :
    ∀ᶠ Q : V →L[ℝ] Y in 𝓝 P, ∀ i j, Adj a Q R n i j → Adj a P R n i j := by
  rw [eventually_all]
  intro i
  rw [eventually_all]
  intro j
  by_cases h : Adj a P R n i j
  · exact Eventually.of_forall fun _ _ => h
  have hl : ContinuousAt (fun Q : V →L[ℝ] Y =>
      (2 + 2 * R + 2 * R * ‖Q‖) * exp (-n)) P := by fun_prop
  have hd : ContinuousAt (fun Q : V →L[ℝ] Y =>
      dist (Q (a.b i)) (Q (a.b j))) P := by fun_prop
  filter_upwards [hl.eventually_lt hd (lt_of_not_ge h)] with Q hQ
  exact fun he => False.elim (hQ.not_ge he)

theorem Admissible.of_fewer_edges {c : a.I → ℝ} (hc : Admissible a P R n c)
    (h : ∀ i j, Adj a Q R n i j → Adj a P R n i j) : Admissible a Q R n c :=
  ⟨hc.pos, fun s hs => hc.bound s fun i hi j hj => h i j (hs i hi j hj)⟩

theorem rootScore_nearby (hp : ∀ i, 0 < (b n).p i) (htotal : ∑ i, (b n).p i = 1)
    (ht : ∀ i, n ≤ (b n).duration i) (hn : 0 < n) (hR : 0 ≤ R) (P : V →L[ℝ] Y) :
    ∀ᶠ Q : V →L[ℝ] Y in 𝓝 P, (∀ q ≥ (0 : ℝ), rootScore b R q n P ≤ rootScore b R q n Q) ∧
      peakRootScore b R n P ≤ peakRootScore b R n Q := by
  obtain ⟨j, _⟩ := Finset.nonempty_of_sum_ne_zero (htotal.trans_ne one_ne_zero)
  filter_upwards [nearby_edges (b n) P R n] with Q h
  have hcell : GridClique (b n) Q R n id := by
    intro i j hij
    change i = j at hij
    rw [Adj, hij, dist_self]
    positivity
  constructor
  · intro q hq
    have hb : BddAbove (gridRoots (b n) Q R n q) := by
      refine ⟨max 0 (gridRenyi (b n) id q / n), ?_⟩
      rintro v ⟨c, hc, hv⟩
      rcases le_total v 0 with hv' | hv'
      · exact hv'.trans (le_max_left _ _)
      exact (grid_root_upper hp htotal hc hcell ht hn hv' hq hv.le).trans (le_max_right _ _)
    apply csSup_le_csSup hb ⟨0, grid_probability_root P R n q hp htotal⟩
    rintro v ⟨c, hc, hv⟩
    exact ⟨c, hc.of_fewer_edges h, hv⟩
  · have hb : BddAbove (gridPeakRoots (b n) Q R n) := by
      refine ⟨max 0 (-log (gridMass (b n) id j) / n), ?_⟩
      rintro v ⟨c, hc, hv⟩
      rcases le_total v 0 with hv' | hv'
      · exact hv'.trans (le_max_left _ _)
      obtain ⟨i, hi⟩ := grid_peak_lower hp hc hcell ht hv' j
      have he := hi.trans (hv.2 ⟨i, rfl⟩)
      change v * n + log (gridMass (b n) id j) ≤ 0 at he
      exact le_trans ((le_div_iff₀ hn).mpr (by linarith only [he])) (le_max_right _ _)
    apply csSup_le_csSup hb ⟨0, grid_peak_probability_root P R n hp j htotal⟩
    rintro v ⟨c, hc, hv⟩
    exact ⟨c, hc.of_fewer_edges h, hv⟩

theorem rootScore_lowerSemicontinuous (hp : ∀ i, 0 < (b n).p i)
    (htotal : ∑ i, (b n).p i = 1) (ht : ∀ i, n ≤ (b n).duration i)
    (hn : 0 < n) (hR : 0 ≤ R) :
    (∀ q ≥ (0 : ℝ), LowerSemicontinuous (rootScore (Y := Y) b R q n)) ∧
      LowerSemicontinuous (peakRootScore (Y := Y) b R n) := by
  constructor
  · intro q hq P t ht'
    exact (rootScore_nearby hp htotal ht hn hR P).mono fun _ h => ht'.trans_le (h.1 q hq)
  · intro P t ht'
    exact (rootScore_nearby hp htotal ht hn hR P).mono fun _ h => ht'.trans_le h.2

end JointCap
