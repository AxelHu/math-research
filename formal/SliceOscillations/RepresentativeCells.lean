import SliceOscillations.Main

/-! A representative can be chosen arbitrarily in each hit cylinder.
Its membership in every coarser cylinder is determined by the word. -/

noncomputable section
set_option maxHeartbeats 250000
namespace SliceOscillations.RepresentativeCells

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open GPRecurrentDensity


variable {v : Circle} {y : ℝ} {n k : ℕ}

def Representatives (v : Circle) (y : ℝ) {n : ℕ} (x : Word n → ℂ) :=
  ∀ w ∈ hit v y univ n, x w ∈ slice v y ∩ cell w

theorem exists_representatives (v : Circle) (y : ℝ) (n : ℕ) :
    ∃ x : Word n → ℂ, Representatives v y x := by
  classical
  have h (w : Word n) : ∃ z, w ∈ hit v y univ n → z ∈ slice v y ∩ cell w := by
    by_cases a : w ∈ hit v y univ n
    · obtain ⟨z,⟨hz,_⟩,hc⟩ := mem_hit.mp a
      exact ⟨z,fun _ => ⟨hz,hc⟩⟩
    exact ⟨0,fun b => (a b).elim⟩
  choose x hx using h
  exact ⟨x,hx⟩

theorem ancestor (kn : k ≤ n) (a : Word n) : ∃ w : Word k, cell a ⊆ cell w := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le kn
  obtain ⟨⟨w,b⟩,rfl⟩ := (Fin.appendEquiv (α := Letter) k m).surjective a
  refine ⟨w,?_⟩
  change cell (Fin.append w b) ⊆ cell w
  rintro _ ⟨z,hz,rfl⟩
  rw [Branches.concatenate]
  exact ⟨_,GPBranchCount.inside b ⟨z,hz,rfl⟩,rfl⟩

open scoped Classical in
theorem filtered {x : Word n → ℂ} (hx : Representatives v y x)
    (kn : k ≤ n) (w : Word k) :
    (hit v y univ n).filter (fun a => x a ∈ cell w) = hit v y (cell w) n := by
  classical
  ext a
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨h,hc⟩
    exact mem_hit.mpr ⟨x a,⟨(hx a h).1,hc⟩,(hx a h).2⟩
  intro h
  obtain ⟨z,⟨hz,hw⟩,hc⟩ := mem_hit.mp h
  have g : a ∈ hit v y univ n := mem_hit.mpr ⟨z,⟨hz,mem_univ _⟩,hc⟩
  obtain ⟨b,sub⟩ := ancestor kn a
  have eq := Panels.unique (sub hc) hw
  exact ⟨g,eq ▸ sub (hx a g).2⟩

theorem covers (k : ℕ) {z : ℂ} (hz : z ∈ tiny.attractor) :
    ∃ w : Word k, z ∈ cell w := by
  obtain ⟨a,rfl⟩ := hz
  exact ⟨addr k a,prefix_mem (addr k a) a (fun _ => rfl)⟩

theorem radius_nonneg (k : ℕ) : 0 ≤ r k :=
  mul_nonneg (by norm_num) (rad_pos k).le

theorem distance {w : Word k} {z t : ℂ} (hz : z ∈ cell w) (ht : t ∈ cell w) :
    dist z t ≤ r k := by
  have h := (edist_le_ediam_of_mem hz ht).trans (GPBranchCount.small w)
  rw [edist_dist] at h
  exact (ENNReal.ofReal_le_ofReal_iff (radius_nonneg k)).mp h

def panelValue (b : Word k → ℝ) (z : ℂ) :=
  ∑ w, (cell w).indicator (fun _ => b w) z

theorem value_of_mem {w : Word k} {z : ℂ} (hz : z ∈ cell w) (b : Word k → ℝ) :
    panelValue b z = b w := by
  unfold panelValue
  rw [Finset.sum_eq_single w]
  · exact Set.indicator_of_mem hz _
  · exact fun a _ h => Set.indicator_of_notMem (fun ha => h (Panels.unique ha hz)) _
  exact fun h => (h (Finset.mem_univ w)).elim

structure Test (S : Set ℂ) (φ : ℂ → ℝ) : Prop where
  measurable : Measurable φ
  bounded : ∀ z ∈ S, |φ z| ≤ 1
  lipschitz : ∀ z ∈ S, ∀ t ∈ S, |φ z - φ t| ≤ dist z t

theorem sampled (v : Circle) (y : ℝ) (φ : ℂ → ℝ) (k : ℕ) {δ : ℝ}
    (osc : ∀ w : Word k, ∀ z ∈ slice v y ∩ cell w, ∀ t ∈ slice v y ∩ cell w,
      |φ z - φ t| ≤ δ) :
    ∃ b : Word k → ℝ, (∀ w, b w = 0 ∨ ∃ z ∈ slice v y, b w = φ z) ∧
      ∀ z ∈ slice v y, |φ z - panelValue b z| ≤ δ := by
  have gen (w : Word k) : ∃ t : ℝ, (t = 0 ∨ ∃ z ∈ slice v y, t = φ z) ∧
      ∀ z ∈ slice v y ∩ cell w, |φ z - t| ≤ δ := by
    by_cases hit : (slice v y ∩ cell w).Nonempty
    · obtain ⟨z,hz⟩ := hit
      exact ⟨φ z,Or.inr ⟨z,hz.1,rfl⟩,fun t ht => osc w t ht z hz⟩
    exact ⟨0,Or.inl rfl,fun z hz => (hit ⟨z,hz⟩).elim⟩
  choose b hb using gen
  refine ⟨b,fun w => (hb w).1,?_⟩
  intro z hz
  obtain ⟨w,hw⟩ := covers k hz.1
  rw [value_of_mem hw]
  exact (hb w).2 z ⟨hz,hw⟩

theorem approximate {φ : ℂ → ℝ} (h : Test (slice v y) φ) (k : ℕ) :
    ∃ b : Word k → ℝ, (∀ w, |b w| ≤ 1) ∧
      ∀ z ∈ slice v y, |φ z - panelValue b z| ≤ r k := by
  obtain ⟨b,hb,close⟩ := sampled v y φ k (δ := r k) (fun _ z hz t ht =>
    (h.lipschitz z hz.1 t ht.1).trans (distance hz.2 ht.2))
  refine ⟨b,fun w => ?_,close⟩
  rcases hb w with e|⟨z,hz,e⟩
  · rw [e,abs_zero]
    exact zero_le_one
  rw [e]
  exact h.bounded z hz

end SliceOscillations.RepresentativeCells
