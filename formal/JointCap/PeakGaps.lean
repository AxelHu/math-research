import JointCap.GridMargin

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {q v R H M : ℝ} {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y}

theorem grid_min_le_renyi {B : Type*} (k : a.I → B) (hp : ∀ i, 0 < a.p i)
    (ht : ∑ i, a.p i = 1) (hq : 1 < q) :
    lawMinEntropy (gridMass a k) ≤ gridRenyi a k q := by
  obtain ⟨j, hj⟩ := grid_peak_exists k ht
  rw [grid_lawMinEntropy hp hj, gridRenyi, if_neg hq.ne']
  apply (le_div_iff_of_neg (sub_neg.mpr hq)).mpr
  have hpow : gridPower a k q ≤ exp ((q-1)*log (gridMass a k (k j))) := by
    let f := fun b => exp ((q - 1) * log (gridMass a k b))
    calc
      _ = ∑ i, a.p i * f (k i) := by
        rw [grid_integral a k f, gridPower]
        exact Finset.sum_congr rfl fun _ hb => (grid_mass_power (gridMass_pos_of_mem hp hb) q).symm
      _ ≤ ∑ i, a.p i * f (k j) := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (log_le_log (gridMass_pos k hp i) (hj i)) (sub_nonneg.mpr hq.le))) (hp i).le
      _ = _ := by rw [← Finset.sum_mul, ht, one_mul]
  have hl := log_le_log (gridPower_pos k hp ht q) hpow
  rw [log_exp] at hl
  exact hl.trans_eq (by ring)

variable [FiniteDimensional ℝ Y] [MeasurableSpace V] [MeasurableSpace Y]
  {μ : Measure V} {X : Set V}

def projectedMinEntropy (μ : Measure V) (P : V →L[ℝ] Y) (n : ℝ) : ℝ :=
  let d := Module.finrank ℝ Y
  lawMinEntropy (cellProbability (μ.map P) (cubeLabel (cubeSide d) n 0 ∘ targetChart Y))

def gridUpperMinDimension (μ : Measure V) (P : V →L[ℝ] Y) : EReal :=
  limsup (fun n : ℝ => ((projectedMinEntropy μ P n / n : ℝ) : EReal)) atTop

/-- The same exponent and neighborhood work for the grid gaps at every
finite order above one. Only the peak comparison at the initial state is needed. -/
theorem peak_gaps_near [BorelSpace V] (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (hs : ∀ n, 0 < n → ChartComparison a μ K (targetChart Y)
      (cubeSide (Module.finrank ℝ Y)) R H M n)
    (hH : 0 ≤ H) (hP : P ∈ K) (hd : (v : EReal) < gridUpperMinDimension μ P) :
    ∃ S ∈ 𝓝[K] P, ∃ w > v, ∀ q > 1, GridGaps a S R H q w (Fin (Module.finrank ℝ Y) → ℤ) := by
  let d := Module.finrank ℝ Y
  let L := targetChart Y
  let c := cubeSide d
  let J := chartBudget L c R M
  let C := log (cubeNeighborCount (Fintype.card (Fin d)) c (‖L‖ * M * R))
  let A := log (cubeNeighborCount (Fintype.card (Fin d)) c 1)
  obtain ⟨n, hn, hn', hsur⟩ := limsup_linear_surplus (f := projectedMinEntropy μ P)
    hd (v * H + log J + A + C) 1
  obtain ⟨b, hb, hw⟩ := hs n hn'
  let k := fun Q : V →L[ℝ] Y => centerCube b Q L c n 0
  have he := (hw P hP 0).2.peak
  change |projectedMinEntropy μ P n - lawMinEntropy (gridMass b (k P))| ≤ C at he
  have ht := add_pos_of_pos_of_nonneg hn' hH
  have hu : v < (lawMinEntropy (gridMass b (k P)) - log J - A) / (n + H) :=
    (lt_div_iff₀ ht).mpr (by linarith only [hsur, (abs_le.mp he).2])
  obtain ⟨w, hvw, hwi⟩ := exists_between hu
  have hmargin := (lt_div_iff₀ ht).mp hwi
  let S := {Q : V →L[ℝ] Y | ∀ i, dist (L (Q (b.b i))) (L (P (b.b i))) ≤ 1 * exp (-n)}
  have hS : S ∈ 𝓝 P := nearby_centers b P L n
  refine ⟨K ∩ S, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hS), w, hvw, ?_⟩
  intro s hs' Q hQ
  have hneigh : ∀ i, k Q i ∈ cubeNeighbors c 1 (k P i) :=
    fun i => cubeNeighbors_mem (cubeSide_pos d) 0 (hQ.2 i)
  have hl := (cubeCoupling_entropy (hb.pos hp) (hb.valid ha).total hneigh).1 s
    (zero_le_one.trans hs'.le)
  change |gridRenyi b (k Q) s - gridRenyi b (k P) s| ≤ A at hl
  have hg := grid_min_le_renyi (k P) (hb.pos hp) (hb.valid ha).total hs'
  exact ⟨n, hn, b, hb, k Q, J, (hw Q hQ.1 0).1.pos, (hw Q hQ.1 0).1.bound,
    by linarith only [hmargin, (abs_le.mp hl).1, hg]⟩

variable [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ]

theorem peak_gaps_gain (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperMinDimension μ P) :
    ∃ R H w : ℝ, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧ 0 ≤ H ∧ (∀ i, a.duration i ≤ H) ∧
      v < w ∧ ∀ q > 1, GridGaps a K R H q w (Fin (Module.finrank ℝ Y) → ℤ) := by
  obtain ⟨R, H, M, hR, hx, hH, _, hs⟩ := normed_grid_comparison ha hp ht hK hne hX hμ
  obtain ⟨j, hj⟩ := hH.1
  have hH₀ := (ht j).le.trans_eq hj
  let B := Fin (Module.finrank ℝ Y) → ℤ
  have hu : ∃ w > v, ∀ q > 1, GridGaps a K R H q w B := by
    refine hK.induction_on (p := fun S => ∃ w > v, ∀ q > 1, GridGaps a S R H q w B)
      ?_ ?_ ?_ ?_
    · exact ⟨v + 1, lt_add_one v, fun _ _ _ h => False.elim h⟩
    · rintro S T hsub ⟨w, hw, hw'⟩
      exact ⟨w, hw, fun s hs P hP => hw' s hs P (hsub hP)⟩
    · rintro S T ⟨w, hw, hw'⟩ ⟨z, hz, hz'⟩
      refine ⟨min w z, lt_min hw hz, ?_⟩
      intro s hs' P hP
      rcases hP with hP | hP
      · exact (hw' s hs').lower hH₀ (min_le_left _ _) P hP
      · exact (hz' s hs').lower hH₀ (min_le_right _ _) P hP
    · intro P hP
      exact peak_gaps_near ha hp hs hH₀ hP (hd P hP)
  obtain ⟨w, hw, hw'⟩ := hu
  exact ⟨R, H, w, hR, hx, hH₀, fun i => hH.2 ⟨i, rfl⟩, hw, hw'⟩
end JointCap
