import JointCap.GridInfinity
import Mathlib.Topology.Order.IntermediateValue

/-! The finite-order supremum over the actual pressure zeros. -/

noncomputable section

open Real

namespace JointCap

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {Q : V →L[ℝ] Y} {R n T J v q : ℝ}
  {k : a.I → B}

def gridRoots (a : Family V) (Q : V →L[ℝ] Y) (R n q : ℝ) : Set ℝ :=
  {v | ∃ c : a.I → ℝ, Admissible a Q R n c ∧ blockPressure a c q v = 0}

theorem blockPressure_continuous (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (c : a.I → ℝ) (q : ℝ) : Continuous (blockPressure a c q) := by
  unfold blockPressure
  by_cases hq : q = 1
  · simp only [if_pos hq]
    fun_prop
  · simp only [if_neg hq]
    have h : Continuous (blockMoment a c q) := by
      unfold blockMoment
      fun_prop
    exact (h.log fun v => (blockMoment_pos hp htotal c q v).ne').div_const _

theorem blockPressure_strictMono (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n) (c : a.I → ℝ) (q : ℝ) :
    StrictMono (blockPressure a c q) := by
  intro x y hxy
  have h := blockPressure_shift hp htotal c q (d := (y - x) * n) (x := x) (y := y)
    fun i => by
      have t := mul_le_mul_of_nonneg_left (htime i) (sub_nonneg.mpr hxy.le)
      rw [sub_mul] at t
      linarith only [t]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (mul_pos (sub_pos.mpr hxy) hn)) h

theorem blockPressure_unique_root (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n) (c : a.I → ℝ) (q : ℝ) :
    ∃! v, blockPressure a c q v = 0 := by
  let f := blockPressure a c q
  let w := -(f 0) / n
  have hw : w * n = -(f 0) := div_mul_cancel₀ _ hn.ne'
  have hcont := blockPressure_continuous hp htotal c q
  have hex : ∃ v, f v = 0 := by
    rcases le_total 0 w with hw' | hw'
    · have h₀ : f 0 ≤ 0 := by linarith only [hw, mul_nonneg hw' hn.le]
      have h₁ : 0 ≤ f w := by
        have h := blockPressure_shift hp htotal c q (d := w * n) (x := 0) (y := w) fun i => by
          rw [zero_mul, add_zero]
          exact mul_le_mul_of_nonneg_left (htime i) hw'
        change w * n + f 0 ≤ f w at h
        rwa [hw, neg_add_cancel] at h
      obtain ⟨v, _, hv⟩ := intermediate_value_Icc hw' hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f 0) (f w) from ⟨h₀, h₁⟩)
      exact ⟨v, hv⟩
    · have h₀ : 0 ≤ f 0 := by linarith only [hw, mul_nonpos_of_nonpos_of_nonneg hw' hn.le]
      have h₁ : f w ≤ 0 := by
        have h := blockPressure_shift hp htotal c q (d := -(w * n)) (x := w) (y := 0) fun i => by
          rw [zero_mul, neg_add_eq_sub, sub_nonpos]
          exact mul_le_mul_of_nonpos_left (htime i) hw'
        change -(w * n) + f w ≤ f 0 at h
        linarith only [hw, h]
      obtain ⟨v, _, hv⟩ := intermediate_value_Icc hw' hcont.continuousOn
        (show (0 : ℝ) ∈ Set.Icc (f w) (f 0) from ⟨h₁, h₀⟩)
      exact ⟨v, hv⟩
  obtain ⟨v, hv⟩ := hex
  exact ⟨v, hv, fun w hw => (blockPressure_strictMono hp htotal htime hn c q).injective
    (hw.trans hv.symm)⟩

theorem grid_probability_root (Q : V →L[ℝ] Y) (R n q : ℝ) (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1) : (0 : ℝ) ∈ gridRoots a Q R n q := by
  refine ⟨a.p, ⟨hp, ?_⟩, ?_⟩
  · intro s _
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => (hp i).le
  · have h : ∀ i, log (a.p i / a.p i) = 0 := fun i => by rw [div_self (hp i).ne', log_one]
    simp [blockPressure, blockMoment, h, htotal]


theorem grid_root_witness (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    (hJ : 0 < J) (hbound : GridBound a Q R n k J)
    (htop : ∀ i, a.duration i ≤ T) (hT : 0 < T) (q : ℝ) :
    ∃ v ∈ gridRoots a Q R n q, max (gridRenyi a k q - log J) 0 / T ≤ v := by
  rcases le_total (gridRenyi a k q - log J) 0 with h | h
  · exact ⟨0, grid_probability_root Q R n q hp htotal, by rw [max_eq_right h, zero_div]⟩
  · rw [max_eq_left h]
    let x := (gridRenyi a k q - log J) / T
    have hx : 0 ≤ x := div_nonneg h hT.le
    have he : x * T = gridRenyi a k q - log J := div_mul_cancel₀ _ hT.ne'
    have hu := grid_pressure_le k hp htotal hJ htop hx q
    obtain ⟨v, hv, _⟩ := blockPressure_unique_root hp htotal htime hn (gridCharge a k J) q
    refine ⟨v, ⟨gridCharge a k J, grid_admissible hp hJ hbound, hv⟩, ?_⟩
    apply (blockPressure_strictMono hp htotal htime hn (gridCharge a k J) q).le_iff_le.mp
    change blockPressure a (gridCharge a k J) q x ≤ _
    linarith only [hu, he, hv]

theorem grid_root_comparison (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    (hJ : 0 < J) (hbound : GridBound a Q R n k J)
    (htop : ∀ i, a.duration i ≤ T) (hT : 0 < T)
    (hcell : GridClique a Q R n k) (hq : 0 ≤ q) :
    max (gridRenyi a k q - log J) 0 / T ≤ sSup (gridRoots a Q R n q) ∧
      sSup (gridRoots a Q R n q) ≤ gridRenyi a k q / n := by
  have h₀ := grid_probability_root Q R n q hp htotal
  have hub : ∀ w ∈ gridRoots a Q R n q, 0 ≤ w → w ≤ gridRenyi a k q / n := by
    rintro w ⟨c, hc, hr⟩ hw
    exact grid_root_upper hp htotal hc hcell htime hn hw hq hr.le
  have hu : ∀ w ∈ gridRoots a Q R n q, w ≤ gridRenyi a k q / n := by
    intro w hw
    rcases le_total w 0 with h | h
    · exact h.trans (hub 0 h₀ le_rfl)
    · exact hub w hw h
  obtain ⟨v, hv, hv'⟩ := grid_root_witness hp htotal htime hn hJ hbound htop hT q
  exact ⟨hv'.trans (le_csSup ⟨_, hu⟩ hv), csSup_le ⟨0, h₀⟩ hu⟩

end JointCap
