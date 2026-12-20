import SliceOscillations

/-! Statements for the 169-map Gaussian grid. Windows are tested in the
fibre before taking the relative closure or relative boundary. -/

noncomputable section
set_option maxHeartbeats 480000
namespace SliceOscillations.Statement

open Set Filter Topology MeasureTheory Measure ProbabilityTheory GaussianPins
open scoped ENNReal
open ConditionalPowers

def fibre (v : Circle) (y : ℝ) := tiny.attractor ∩ project v ⁻¹' {y}

def hits (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Fin n → Fin 169 =>
    (fibre v y ∩ U ∩ (tiny.wordMap n w '' tiny.attractor)).Nonempty).card

def normalized (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :=
  ENNReal.ofReal ((125/169 : ℝ)^n) * (hits v y U n : ℝ≥0∞)

def tail (v : Circle) (n : ℕ) :=
  volume (project (v * tiny.unit⁻¹^n) '' tiny.attractor)

theorem fixed_direction (v : Circle) :
    let s := Real.log 169 / Real.log 125 - 1
    let ν := tiny.natural.map (project v)
    (∀ n, ∫⁻ y, normalized v y univ n = tail v n) ∧
    (∀ᵐ y ∂volume, hausdorffMeasure s (fibre v y) = 0 ∧
      ∀ U : Set ℂ, liminf (normalized v y U) atTop = 0 ∧
        limsup (normalized v y U) atTop ≤ 50 * ν.rnDeriv volume y ∧
        50 * ν.rnDeriv volume y < ∞) ∧
    (ν ⟂ₘ volume → ∀ᵐ y ∂volume, ∀ U : Set ℂ, Tendsto (normalized v y U) atTop (𝓝 0)) :=
  ⟨GPCountBudget.first_moment v,GPMultiplicity.all_directions v,GPMultiplicity.singular⟩

theorem return_scales {v : Circle} (ac : tiny.natural.map (project v) ≪ volume)
    {i : ℕ → ℕ} (hi : Tendsto i atTop atTop) {L : ℝ≥0∞}
    (ht : Tendsto (tail v ∘ i) atTop (𝓝 L)) {A : Set ℝ} (ma : MeasurableSet A) :
    Tendsto (fun j => ∫⁻ y in A, normalized v y univ (i j)) atTop
      (𝓝 (L * tiny.natural.map (project v) A)) :=
  GPCountWeak.on_sets ac hi ht ma

def rim (S U : Set ℂ) := closure (S ∩ U) ∩ closure (S ∩ Uᶜ)

def traceInterior (S U : Set ℂ) := (closure (S ∩ Uᶜ))ᶜ

def panel {k : ℕ} (F : Finset (Fin k → Fin 169)) :=
  ⋃ w ∈ F, tiny.wordMap k w '' tiny.attractor

theorem closure_invariance (v : Circle) (y : ℝ) (U : Set ℂ) (n : ℕ) :
    hits v y U n = hits v y (closure (fibre v y ∩ U)) n :=
  Closure.counts v y U n

/-- The interior expression is evaluated against a measure carried
by S. It therefore has the mass of the relative interior in S. -/
def windowBounds (v : Circle) (y : ℝ) (M : ℝ≥0∞) :=
  let S := fibre v y
  let κ := condDistrib id (project v) tiny.natural y
  let H := fun U => limsup (normalized v y U) atTop
  (∀ U : Set ℂ,
    liminf (normalized v y U) atTop = 0 ∧
    M * κ (traceInterior S U) ≤ H U ∧
    M * κ (traceInterior S (closure (S ∩ U))) ≤ H U ∧
    H U ≤ M * κ (closure (S ∩ U))) ∧
  (∀ U : Set ℂ, κ (rim S U) = 0 → H U = M * κ U) ∧
  (∀ k (F : Finset (Fin k → Fin 169)),
    rim S (panel F) = ∅ ∧ H (panel F) = M * κ (panel F))

def recovery (v : Circle) (y : ℝ) (M : ℝ≥0∞) :=
  let S := fibre v y
  let κ := condDistrib id (project v) tiny.natural y
  (∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun j => normalized v y univ (i j)) atTop (𝓝 M)) ∧
  (∀ i : ℕ → ℕ, Tendsto i atTop atTop →
    Tendsto (fun j => normalized v y univ (i j)) atTop (𝓝 M) →
    ∀ U : Set ℂ, κ (rim S U) = 0 →
      Tendsto (fun j => normalized v y U (i j)) atTop (𝓝 (M * κ U)) ∧
      Tendsto (fun j => (hits v y U (i j) : ℝ≥0∞) / hits v y univ (i j)) atTop (𝓝 (κ U)))

def openPieces (v : Circle) (y : ℝ) :=
  let S := fibre v y
  let κ := condDistrib id (project v) tiny.natural y
  (∀ U : Set ℂ, IsOpen U → (S ∩ U).Nonempty →
    dimH (S ∩ U) = ENNReal.ofReal (Real.log 169 / Real.log 125 - 1) ∧
    Tendsto (fun n : ℕ => Real.log (hits v y U n) / n) atTop (𝓝 (Real.log (169/125)))) ∧
  (∀ ε : ℝ≥0∞, 0 < ε →
    ∃ U : Set ℂ, IsOpen U ∧ κ U < ε ∧ S ⊆ closure (S ∩ U) ∧
      ∀ n, hits v y U n = hits v y univ n)

theorem almost_all :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧ ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      let N := project v '' tiny.attractor
      let ν := tiny.natural.map (project v)
      let f := ν.rnDeriv volume
      let κ := condDistrib id (project v) tiny.natural
      let L := limsup (tail v) atTop
      let s := Real.log 169 / Real.log 125 - 1
      0 < volume N ∧ volume N ≤ L ∧ L ≤ C ∧
      ν ≪ volume.restrict N ∧ volume.restrict N ≪ ν ∧
      (∀ᵐ y ∂volume, limsup (normalized v y univ) atTop = C * f y) ∧
      ∀ᵐ y ∂volume.restrict N,
        let M := C * f y
        0 < M ∧ M ≠ ∞ ∧ limsup (normalized v y univ) atTop = M ∧
        (ConditionalPowers.FibreMeasure.exactLocal (κ y) s ∧ dimH (fibre v y) = ENNReal.ofReal s) ∧
        (κ y).support = fibre v y ∧ hausdorffMeasure s (fibre v y) = 0 ∧
        windowBounds v y M ∧ recovery v y M ∧ openPieces v y := by
  obtain ⟨C,hp,cap,h⟩ := Main.common
  refine ⟨C,hp,cap,?_⟩
  filter_upwards [h] with θ q
  obtain ⟨d,a⟩ := q
  refine ⟨d.length_pos,d.recurrent,d.peak_le,d.forward,d.reverse,d.total_density,?_⟩
  filter_upwards [a] with y t
  refine ⟨t.positive,t.finite,t.total,t.exactDimension,t.supported,t.critical,
    ⟨t.bounds,t.continuity,t.panels⟩,⟨t.attain,t.recover⟩,t.openPieces,?_⟩
  intro ε hε
  obtain ⟨U,op,small,dense,all⟩ := t.dense ε hε
  exact ⟨U,op,small,dense,fun n => congrArg Finset.card (all n)⟩

#print axioms fixed_direction
#print axioms return_scales
#print axioms closure_invariance
#print axioms almost_all

end SliceOscillations.Statement
