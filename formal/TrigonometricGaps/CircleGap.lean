import TrigonometricGaps.CircleLift

/-!
# Sharp missing arcs for arbitrary probabilities on the unit circle

The vanishing frequencies are determined by the measure itself. The first step
bounds a gap for that actual zero set. Only then do we prove that the proposed
extremal law has no additional zeros among the first frequencies.
-/

noncomputable section

open Set MeasureTheory Real

namespace TrigonometricGaps.Circle

/-- The positive frequencies in the first block with nonzero coefficient. -/
def active (τ : Measure UnitAddCircle) (N : ℕ) : Finset ℕ :=
  (Finset.Ioc 0 N).filter fun n => coefficient τ n ≠ 0

theorem active_subset (τ : Measure UnitAddCircle) (N : ℕ) :
    active τ N ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _

theorem mem_active {τ : Measure UnitAddCircle} {N n : ℕ} :
    n ∈ active τ N ↔ (0 < n ∧ n ≤ N) ∧ coefficient τ n ≠ 0 := by
  rw [active, Finset.mem_filter, Finset.mem_Ioc]

/-- The upper bound on missing length in turns. -/
def gap (N k : ℕ) : ℝ := (2 * (k : ℝ) + 1) / ((N : ℝ) + k + 1)

/-- The extremizer is the projection of the explicit cosine-product law.
When all coefficients survive, it is just a point mass. -/
def gridLaw (N k : ℕ) (c : ℝ) : Measure UnitAddCircle :=
  if k = N then Measure.dirac (project c)
  else (Angular.atomic N k c (Grid.weights N k)).map project

variable {N k : ℕ} {τ : Measure UnitAddCircle} {c g : ℝ}

theorem gap_self (N : ℕ) : gap N N = 1 := by
  unfold gap
  rw [two_mul, div_self (by positivity)]

theorem gap_strictMono (N : ℕ) : StrictMono (gap N) := by
  intro i j hij
  have hlt : (i : ℝ) < j := by exact_mod_cast hij
  unfold gap
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_pos (show 0 < 2 * (N : ℝ) + 1 by positivity) (sub_pos.mpr hlt)]

theorem gap_mem (hk : k ≤ N) : gap N k ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by unfold gap; positivity, ?_⟩
  exact ((gap_strictMono N).monotone hk).trans_eq (gap_self N)

theorem one_sub_gap (hk : k ≤ N) : 1 - gap N k = Grid.radius N k / π := by
  unfold gap Grid.radius Grid.len
  push_cast [Nat.cast_sub hk]
  field_simp
  ring

private theorem full_gap_dirac [IsProbabilityMeasure τ] (h : Omits τ c 1) :
    τ = Measure.dirac (project c) := by
  have hs : τ.support ⊆ {project c} := by
    simpa using (omits_iff_support le_rfl).mp h
  have hs' : ∀ᵐ z ∂τ, z ∈ τ.support := Measure.support_mem_ae
  have he : (fun z => z) =ᵐ[τ] (fun _ => project c) := hs'.mono fun _ hz => hs hz
  have hmap : τ.map (fun z => z) = τ.map (fun _ => project c) := Measure.map_congr he
  rwa [Measure.map_id', Measure.map_const, measure_univ, one_smul] at hmap

private theorem missing_arc_of_lt [IsProbabilityMeasure τ]
    (hk : k < N) (hcard : (active τ N).card = k) (hg : g ≤ 1) (h : Omits τ c g) :
    g ≤ gap N k ∧ (g = gap N k → active τ N = Finset.Ioc 0 k ∧ τ = gridLaw N k c) := by
  let A := Finset.Ioc 0 N \ active τ N
  have ha : A ⊆ Finset.Ioc 0 N := Finset.sdiff_subset
  have hsize : A.card = N - k := by
    unfold A
    rw [Finset.card_sdiff_of_subset (active_subset τ N),
      Nat.card_Ioc, Nat.sub_zero, hcard]
  have hsub : N - A.card = k := by omega
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  letI : Nonempty A := hne.to_subtype
  obtain ⟨μ, hμ, hs, hmap⟩ := (omits_iff_lift hg).mp h
  have hz : ∀ i : A, Dual.fourier μ (spectrum A i) = 0 := by
    intro i
    obtain ⟨hi, hi'⟩ := Finset.mem_sdiff.mp i.property
    change Dual.fourier μ (i.val : ℝ) = 0
    rw [← coefficient_map, hmap]
    by_contra hn
    exact hi' (Finset.mem_filter.mpr ⟨hi, hn⟩)
  have hupper : Dual.M (spectrum A) ≤ 1 - g :=
    (Dual.supportsDual_iff_M_le (spectrum_pos ha) c (sub_nonneg.mpr hg)).mp ⟨μ, hμ, hs, hz⟩
  have hmin := TrigonometricGaps.minimum ha hne
  rw [← radius_card ha, hsub, ← one_sub_gap hk.le] at hmin
  refine ⟨by linarith [hmin.1], ?_⟩
  intro heq
  have hA : A = Finset.Ioc k N := hmin.2.mp (le_antisymm (heq ▸ hupper) hmin.1)
  constructor
  · calc
      active τ N = Finset.Ioc 0 N \ A :=
        (Finset.sdiff_sdiff_eq_self (active_subset τ N)).symm
      _ = Finset.Ioc 0 k := by
        rw [hA]
        ext n
        simp only [Finset.mem_sdiff, Finset.mem_Ioc]
        omega
  · rw [heq, one_sub_gap hk.le] at hs
    rw [hA] at hz
    have he := (final_probability hk c μ).mp ⟨hμ, hs, hz⟩
    rw [gridLaw, if_neg hk.ne, ← he, hmap]

/-- The missing-arc bound and its equality case. The centre is that of the
retained interval. The formula includes length one and point masses. -/
theorem missing_arc [IsProbabilityMeasure τ] (hcard : (active τ N).card = k)
    (hg : g ∈ Icc (0 : ℝ) 1) (h : Omits τ c g) :
    g ≤ gap N k ∧ (g = gap N k → active τ N = Finset.Ioc 0 k ∧ τ = gridLaw N k c) := by
  have hk : k ≤ N := by
    simpa only [hcard, Nat.card_Ioc, Nat.sub_zero] using Finset.card_le_card (active_subset τ N)
  rcases hk.eq_or_lt with he | hlt
  · rw [he] at hcard ⊢
    rw [gap_self]
    refine ⟨hg.2, fun hfull => ?_⟩
    have heq : active τ N = Finset.Ioc 0 N :=
      Finset.eq_of_subset_of_card_le (active_subset τ N) (by simp [hcard])
    rw [gridLaw, if_pos rfl]
    exact ⟨heq, full_gap_dirac (hfull ▸ h)⟩
  · exact missing_arc_of_lt hlt hcard hg.2 h

private theorem gridLaw_data (hk : k ≤ N) (c : ℝ) :
    IsProbabilityMeasure (gridLaw N k c) ∧ Omits (gridLaw N k c) c (gap N k) ∧
      active (gridLaw N k c) N ⊆ Finset.Ioc 0 k := by
  rcases hk.eq_or_lt with he | hlt
  · subst k
    rw [gap_self, gridLaw, if_pos rfl]
    refine ⟨inferInstance, ?_, active_subset _ _⟩
    rw [omits_iff_support le_rfl]
    have hs : (Measure.dirac (project c)).support ⊆ {project c} := by
      apply Measure.support_subset_of_isClosed isClosed_singleton
      change ∀ᵐ z ∂Measure.dirac (project c), z ∈ ({project c} : Set UnitAddCircle)
      simp
    simpa using hs
  · let μ := Angular.atomic N k c (Grid.weights N k)
    obtain ⟨hμ, hs, hz⟩ := (final_probability hlt c μ).mpr rfl
    rw [gridLaw, if_neg hlt.ne]
    have hp : IsProbabilityMeasure (μ.map project) :=
      Measure.isProbabilityMeasure_map continuous_project.measurable.aemeasurable
    change IsProbabilityMeasure (μ.map project) ∧ Omits (μ.map project) c (gap N k) ∧
      active (μ.map project) N ⊆ Finset.Ioc 0 k
    refine ⟨hp, ?_, ?_⟩
    · apply (omits_iff_lift (gap_mem hlt.le).2).mpr
      rw [one_sub_gap hlt.le]
      exact ⟨μ, hμ, hs, rfl⟩
    · intro n hn
      obtain ⟨⟨hn0, hnN⟩, hne⟩ := mem_active.mp hn
      apply Finset.mem_Ioc.mpr
      refine ⟨hn0, le_of_not_gt fun hkn => hne ?_⟩
      rw [coefficient_map]
      exact hz ⟨n, Finset.mem_Ioc.mpr ⟨hkn, hnN⟩⟩

/-- Sharpness for each admissible count. An extra zero would contradict the
bound already proved, by strict increase of the gap as a function of the count. -/
theorem gridLaw_sharp (hk : k ≤ N) (c : ℝ) :
    IsProbabilityMeasure (gridLaw N k c) ∧ Omits (gridLaw N k c) c (gap N k) ∧
      active (gridLaw N k c) N = Finset.Ioc 0 k := by
  obtain ⟨hp, homit, hsub⟩ := gridLaw_data hk c
  have hgap : gap N k ≤ gap N (active (gridLaw N k c) N).card :=
    (missing_arc (N := N) rfl (gap_mem hk) homit).1
  have hr : k ≤ (active (gridLaw N k c) N).card := (gap_strictMono N).le_iff_le.mp hgap
  exact ⟨hp, homit, Finset.eq_of_subset_of_card_le hsub (by simpa using hr)⟩

/-- Fixed-centre equality is attained by exactly one circle probability. -/
theorem unique_gridLaw (hk : k ≤ N) (c : ℝ) :
    ∃! τ : Measure UnitAddCircle, IsProbabilityMeasure τ ∧
      (active τ N).card = k ∧ Omits τ c (gap N k) := by
  obtain ⟨hp, hom, he⟩ := gridLaw_sharp hk c
  refine ⟨gridLaw N k c, ⟨hp, by rw [he, Nat.card_Ioc, Nat.sub_zero], hom⟩, ?_⟩
  rintro τ ⟨hτ, hc, h⟩
  exact ((missing_arc hc (gap_mem hk) h).2 rfl).2

end TrigonometricGaps.Circle
