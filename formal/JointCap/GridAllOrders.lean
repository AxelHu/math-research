import JointCap.GridGeometry
import JointCap.GridWindow
import JointCap.GridPeakWindow

/-! The same grid and budget give simultaneous bounds on the actual suprema
of admissible pressure zeros, including both endpoints. -/

noncomputable section

open Real MeasureTheory

namespace JointCap

variable {V Y B ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A finite-order interval for each q, and an interval at infinity using
an attained maximum of the cell masses. -/
structure GridWindows (a : Family V) (Q : V →L[ℝ] Y) (R n T : ℝ) (k : a.I → B) (J : ℝ) :
    Prop where
  pos : 0 < J
  bound : GridBound a Q R n k J
  clique : GridClique a Q R n k
  finite : ∀ q : ℝ, 0 ≤ q →
    max (gridRenyi a k q - log J) 0 / T ≤ sSup (gridRoots a Q R n q) ∧
      sSup (gridRoots a Q R n q) ≤ gridRenyi a k q / n
  peak : ∃ j, (∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) ∧
    max (-log (gridMass a k (k j)) - log J) 0 / T ≤ sSup (gridPeakRoots a Q R n) ∧
      sSup (gridPeakRoots a Q R n) ≤ -log (gridMass a k (k j)) / n

variable {R n T M c H r : ℝ} {a b : Family V} {Q : V →L[ℝ] Y}

theorem gridWindows_of_geometry {k : a.I → B} {J : ℝ}
    (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hn : 0 < n) (hT : 0 < T) (ht : ∀ i, n ≤ a.duration i ∧ a.duration i ≤ T)
    (hg : 0 < J ∧ GridBound a Q R n k J ∧ GridClique a Q R n k) :
    GridWindows a Q R n T k J := by
  obtain ⟨hJ, hb, hc⟩ := hg
  obtain ⟨j, hj⟩ := grid_peak_exists k htotal
  have hl := fun i => (ht i).1
  have hu := fun i => (ht i).2
  exact ⟨hJ, hb, hc, fun _ hq => grid_root_comparison hp htotal hl hn hJ hb hu hT hc hq,
    j, hj, grid_peak_root_comparison hp htotal hl hn hJ hb hu hT hc hj⟩

theorem centerCube_all_orders [Fintype ι] {φ : Y → EuclideanSpace ℝ ι}
    (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hn : 0 < n) (hT : 0 < T) (ht : ∀ i, n ≤ a.duration i ∧ a.duration i ≤ T)
    (hφ : Isometry φ) (hc : 0 < c) (hd : (Fintype.card ι : ℝ) * c^2 ≤ 1)
    (hR : 0 ≤ R) (hM : ‖Q‖ ≤ M) (o : ι → ℝ) :
    GridWindows a Q R n T (centerCube a Q φ c n o) (cubeBudget (Fintype.card ι) c R M) :=
  gridWindows_of_geometry hp htotal hn hT ht (centerCube_geometry a hφ hc hd hR hM n o)

section Orthogonal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} {K : Set (V →L[ℝ] E)}

/-- One stopping family at every positive scale, with constants independent
of the observation, grid origin, order and stopping time. -/
theorem stopped_orthoCube_all_orders (ha : a.Valid μ K)
    (hp : ∀ i, 0 < a.p i) (hr : 0 < r) (hlo : ∀ i, r ≤ a.duration i)
    (hhi : ∀ i, a.duration i ≤ H) (hR : 0 ≤ R) (hM : ∀ P ∈ K, ‖P‖ ≤ M)
    (hn : 0 < n) :
    ∃ b : Family V, Family.First a n b ∧
      ∀ P ∈ K, ∀ o : Fin (Module.finrank ℝ E) → ℝ,
        let d := Module.finrank ℝ E
        GridWindows b P R n (n + H) (orthoCube b P n o) (cubeBudget d (cubeSide d) R M) := by
  obtain ⟨i, _⟩ := Finset.nonempty_of_sum_ne_zero (ha.total.trans_ne one_ne_zero)
  have hH := hr.trans_le ((hlo i).trans (hhi i))
  obtain ⟨b, hs⟩ := Family.first_exists hr hlo n
  have ht := hs.duration hhi (by linarith only [hH, hn])
  refine ⟨b, hs, fun P hP o => ?_⟩
  exact gridWindows_of_geometry (hs.pos hp) (hs.valid ha).total hn (add_pos hn hH) ht
    (orthoCube_geometry b hR (hM P hP) n o)

end Orthogonal

end JointCap
