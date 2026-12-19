import JointCap.GridInfinity

/-! At infinity the pressure zero is the smallest normalized log charge. -/

noncomputable section

open Real

namespace JointCap

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {Q : V →L[ℝ] Y} {R n T J : ℝ}
  {k : a.I → B} {c : a.I → ℝ}

def IsPeakRoot (a : Family V) (c : a.I → ℝ) (v : ℝ) : Prop :=
  IsGreatest (Set.range fun i => v * a.duration i + log (a.p i / c i)) 0

def gridPeakRoots (a : Family V) (Q : V →L[ℝ] Y) (R n : ℝ) : Set ℝ :=
  {v | ∃ c : a.I → ℝ, Admissible a Q R n c ∧ IsPeakRoot a c v}

theorem le_peak_root (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    {x y : ℝ} (hx : ∀ i, x * a.duration i + log (a.p i / c i) ≤ 0)
    (hy : IsPeakRoot a c y) : x ≤ y := by
  obtain ⟨i, hi⟩ := hy.1
  change y * a.duration i + log (a.p i / c i) = 0 at hi
  apply (mul_le_mul_iff_left₀ (hn.trans_le (htime i))).mp
  linarith only [hi, hx i]

theorem grid_peak_unique_root (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n) (c : a.I → ℝ) :
    ∃! v, IsPeakRoot a c v := by
  have hpos := fun i => hn.trans_le (htime i)
  have hne := Finset.nonempty_of_sum_ne_zero (htotal.trans_ne one_ne_zero)
  let f := fun i => -log (a.p i / c i) / a.duration i
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ f hne
  have hle (i : a.I) : f j * a.duration i + log (a.p i / c i) ≤ 0 := by
    have h : f j * a.duration i ≤ -log (a.p i / c i) :=
      (le_div_iff₀ (hpos i)).mp (hj i (Finset.mem_univ i))
    linarith only [h]
  have hr : IsPeakRoot a c (f j) := by
    refine ⟨⟨j, ?_⟩, ?_⟩
    · change f j * a.duration j + log (a.p j / c j) = 0
      dsimp [f]
      rw [div_mul_cancel₀ _ (hpos j).ne', neg_add_cancel]
    · rintro _ ⟨i, rfl⟩
      exact hle i
  refine ⟨f j, hr, fun v hv => le_antisymm ?_ (le_peak_root htime hn hle hv)⟩
  exact le_peak_root htime hn (fun i => hv.2 ⟨i, rfl⟩) hr

theorem grid_peak_probability_root (Q : V →L[ℝ] Y) (R n : ℝ)
    (hp : ∀ i, 0 < a.p i) (j : a.I) (htotal : ∑ i, a.p i = 1) :
    (0 : ℝ) ∈ gridPeakRoots a Q R n := by
  have h (i : a.I) : 0 * a.duration i + log (a.p i / a.p i) = 0 := by
    rw [zero_mul, zero_add, div_self (hp i).ne', log_one]
  refine ⟨a.p, ⟨hp, ?_⟩, ⟨j, h j⟩, ?_⟩
  · intro s _
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => (hp i).le
  · rintro _ ⟨i, rfl⟩
    exact (h i).le

theorem grid_peak_root_witness (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    (hJ : 0 < J) (hbound : GridBound a Q R n k J)
    (htop : ∀ i, a.duration i ≤ T) (hT : 0 < T)
    {j : a.I} (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) :
    ∃ v ∈ gridPeakRoots a Q R n, max (-log (gridMass a k (k j)) - log J) 0 / T ≤ v := by
  rcases le_total (-log (gridMass a k (k j)) - log J) 0 with h | h
  · exact ⟨0, grid_peak_probability_root Q R n hp j htotal, by rw [max_eq_right h, zero_div]⟩
  · rw [max_eq_left h]
    let x := (-log (gridMass a k (k j)) - log J) / T
    have hx : 0 ≤ x := div_nonneg h hT.le
    have he : x * T = -log (gridMass a k (k j)) - log J := div_mul_cancel₀ _ hT.ne'
    obtain ⟨v, hv, _⟩ := grid_peak_unique_root htotal htime hn (gridCharge a k J)
    refine ⟨v, ⟨gridCharge a k J, grid_admissible hp hJ hbound, hv⟩, ?_⟩
    apply le_peak_root htime hn _ hv
    intro i
    exact (grid_peak_upper hp hJ htop hx hj i).trans (by linarith only [he])

theorem grid_peak_root_comparison (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n)
    (hJ : 0 < J) (hbound : GridBound a Q R n k J)
    (htop : ∀ i, a.duration i ≤ T) (hT : 0 < T)
    (hcell : GridClique a Q R n k)
    {j : a.I} (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) :
    max (-log (gridMass a k (k j)) - log J) 0 / T ≤ sSup (gridPeakRoots a Q R n) ∧
      sSup (gridPeakRoots a Q R n) ≤ -log (gridMass a k (k j)) / n := by
  have h₀ := grid_peak_probability_root Q R n hp j htotal
  have hub : ∀ w ∈ gridPeakRoots a Q R n, 0 ≤ w → w ≤ -log (gridMass a k (k j)) / n := by
    rintro w ⟨c, hc, hr⟩ hw
    obtain ⟨i, hi⟩ := grid_peak_lower hp hc hcell htime hw j
    have h : w * n + log (gridMass a k (k j)) ≤ 0 := hi.trans (hr.2 ⟨i, rfl⟩)
    exact (le_div_iff₀ hn).mpr (by linarith only [h])
  have hu : ∀ w ∈ gridPeakRoots a Q R n, w ≤ -log (gridMass a k (k j)) / n := by
    intro w hw
    rcases le_total w 0 with h | h
    · exact h.trans (hub 0 h₀ le_rfl)
    · exact hub w hw h
  obtain ⟨v, hv, hv'⟩ := grid_peak_root_witness hp htotal htime hn hJ hbound htop hT hj
  exact ⟨hv'.trans (le_csSup ⟨_, hu⟩ hv), csSup_le ⟨0, h₀⟩ hu⟩

end JointCap
