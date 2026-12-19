import JointCap.GridScaleData

/-! The infima over observations are minima at each fixed time. There
are only finitely many edge relations and equality relations on labels. -/

noncomputable section

open Real MeasureTheory
open scoped Classical

namespace JointCap

variable {ι D : Type*} {S : Set ι} {g : ℝ → ι → ℝ} {n : ℝ}

def ScaleAttained (S : Set ι) (g : ℝ → ι → ℝ) (n : ℝ) : Prop :=
  ∃ i ∈ S, g n i = scaleValue S g n ∧ ∀ j ∈ S, g n i ≤ g n j

theorem scale_attained_of_finite [Finite D] (hne : S.Nonempty) (key : ι → D)
    (h : ∀ i j, key i = key j → g n i = g n j) : ScaleAttained S g n := by
  obtain ⟨a, ha⟩ := hne
  letI : Nonempty ι := ⟨a⟩
  let f := fun z => g n (Function.invFun key z)
  have hf : (g n '' S).Finite := by
    refine (Set.finite_range f).subset ?_
    rintro _ ⟨i, _, rfl⟩
    exact ⟨key i, h _ i (Function.invFun_eq ⟨i, rfl⟩)⟩
  have hex : hf.toFinset.Nonempty := ⟨g n a, hf.mem_toFinset.mpr ⟨a, ha, rfl⟩⟩
  obtain ⟨x, hx, ht⟩ := Finset.exists_min_image hf.toFinset id hex
  obtain ⟨i, hi, rfl⟩ := hf.mem_toFinset.mp hx
  have hle (j : ι) (hj : j ∈ S) : g n i ≤ g n j := ht _ (hf.mem_toFinset.mpr ⟨j, hj, rfl⟩)
  have hmin : IsLeast (g n '' S) (g n i) := by
    refine ⟨⟨i, hi, rfl⟩, ?_⟩
    rintro _ ⟨j, hj, rfl⟩
    exact hle j hj
  exact ⟨i, hi, hmin.csInf_eq.symm, hle⟩

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a : Family V} {b : ℝ → Family V} {K : Set (V →L[ℝ] Y)}
  {P Q : V →L[ℝ] Y} {R H J C q : ℝ}

theorem admissible_of_same_edges (h : Adj a P R n = Adj a Q R n) (c : a.I → ℝ) :
    Admissible a P R n c ↔ Admissible a Q R n c := by
  constructor
  · rintro ⟨hp, hb⟩
    exact ⟨hp, fun s hs => hb s (by rwa [h])⟩
  · rintro ⟨hp, hb⟩
    exact ⟨hp, fun s hs => hb s (by rwa [← h])⟩

theorem rootScore_attained (hne : K.Nonempty) (b : ℝ → Family V) (R q n : ℝ) :
    ScaleAttained K (rootScore b R q) n := by
  apply scale_attained_of_finite hne (fun P => Adj (b n) P R n)
  intro P Q h
  have he : gridRoots (b n) P R n q = gridRoots (b n) Q R n q := by
    ext v
    simp only [gridRoots, Set.mem_setOf_eq, admissible_of_same_edges h]
  exact congrArg sSup he

theorem peakRootScore_attained (hne : K.Nonempty) (b : ℝ → Family V) (R n : ℝ) :
    ScaleAttained K (peakRootScore b R) n := by
  apply scale_attained_of_finite hne (fun P => Adj (b n) P R n)
  intro P Q h
  have he : gridPeakRoots (b n) P R n = gridPeakRoots (b n) Q R n := by
    ext v
    simp only [gridPeakRoots, Set.mem_setOf_eq, admissible_of_same_edges h]
  exact congrArg sSup he

theorem same_cells_entropy {k l : a.I → B} (hp : ∀ i, 0 < a.p i)
    (htotal : ∑ i, a.p i = 1)
    (h : (fun i j => k i = k j) = (fun i j => l i = l j)) :
    (∀ q : ℝ, gridRenyi a k q = gridRenyi a l q) ∧
      lawMinEntropy (gridMass a k) = lawMinEntropy (gridMass a l) := by
  have he (i : a.I) : gridMass a k (k i) = gridMass a l (l i) := by
    have hs : (Finset.univ.filter fun j => k j = k i) =
        (Finset.univ.filter fun j => l j = l i) := by
      ext j
      simp only [Finset.mem_filter, congrFun (congrFun h j) i]
    rw [gridMass, gridMass, hs]
  have hc : gridCharge a k 1 = gridCharge a l 1 := by
    funext i
    rw [gridCharge, gridCharge, he i]
  constructor
  · intro r
    have hz := grid_pressure_zero k hp htotal zero_lt_one r
    rw [hc, grid_pressure_zero l hp htotal zero_lt_one] at hz
    exact (sub_right_inj.mp hz).symm
  · obtain ⟨j, hj⟩ := grid_peak_exists k htotal
    have hj' (i : a.I) : gridMass a l (l i) ≤ gridMass a l (l j) := by
      rw [← he i, ← he j]
      exact hj i
    rw [grid_lawMinEntropy hp hj, grid_lawMinEntropy hp hj', he j]

variable [FiniteDimensional ℝ Y] [MeasurableSpace V] [MeasurableSpace Y]
  [BorelSpace V] {μ : Measure V}

theorem StoppedGrids.attained (s : StoppedGrids a μ K R H J C b)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (hne : K.Nonempty) (hn : 1 ≤ n) :
    (∀ q : ℝ, ScaleAttained K (clippedScore H (log J) (stoppedEntropy b q)) n) ∧
      ScaleAttained K (clippedScore H (log J) (stoppedMinEntropy b)) n := by
  let key := fun (P : V →L[ℝ] Y) i j => stoppedLabel b n P i = stoppedLabel b n P j
  have hb := s.first n hn
  have he (P Q : V →L[ℝ] Y) (h : key P = key Q) :=
    same_cells_entropy (k := stoppedLabel b n P) (l := stoppedLabel b n Q)
      (hb.pos hp) (hb.valid ha).total h
  constructor
  · intro r
    apply scale_attained_of_finite hne key
    intro P Q h
    rw [clippedScore, clippedScore, stoppedEntropy, stoppedEntropy, (he P Q h).1 r]
  · apply scale_attained_of_finite hne key
    intro P Q h
    rw [clippedScore, clippedScore, stoppedMinEntropy, stoppedMinEntropy, (he P Q h).2]

end JointCap
