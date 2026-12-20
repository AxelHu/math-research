import SliceOscillations

/-! A direct reading of the bounded Lipschitz and weak limit results
in terms of real test functions and one point per hit word. -/

noncomputable section
set_option maxHeartbeats 430000
namespace SliceOscillations.RecoveryStatement

open Set Filter Topology MeasureTheory Measure ProbabilityTheory GaussianPins
open scoped ENNReal

abbrev Word (n : ℕ) := Fin n → Fin 169

def fibre (v : Circle) (y : ℝ) := tiny.attractor ∩ project v ⁻¹' {y}

def words (v : Circle) (y : ℝ) (n : ℕ) : Finset (Word n) := by
  classical
  exact Finset.univ.filter fun w : Word n =>
    (fibre v y ∩ univ ∩ (tiny.wordMap n w '' tiny.attractor)).Nonempty

def choice (v : Circle) (y : ℝ) {n : ℕ} (x : Word n → ℂ) :=
  ∀ w ∈ words v y n, x w ∈ fibre v y ∩ (tiny.wordMap n w '' tiny.attractor)

def mass (v : Circle) (y : ℝ) (n : ℕ) :=
  (125/169 : ℝ)^n * (words v y n).card

def empirical (v : Circle) (y : ℝ) {n : ℕ} (x : Word n → ℂ) (φ : ℂ → ℝ) :=
  (125/169 : ℝ)^n * ∑ w ∈ words v y n, φ (x w)

def distance (v : Circle) (y : ℝ) (M : ℝ≥0∞) {n : ℕ} (x : Word n → ℂ) :=
  let κ := condDistrib id (project v) tiny.natural y
  let S := fibre v y
  sSup {t : ℝ | ∃ φ : ℂ → ℝ, Measurable φ ∧
    (∀ z ∈ S, |φ z| ≤ 1) ∧
    (∀ z ∈ S, ∀ w ∈ S, |φ z - φ w| ≤ dist z w) ∧
    t = |empirical v y x φ - M.toReal * ∫ z, φ z ∂κ|}

theorem distance_eq (v : Circle) (y : ℝ) (M : ℝ≥0∞) {n : ℕ} (x : Word n → ℂ) :
    distance v y M x = BoundedLipschitz.dBL v y M x := by
  unfold distance BoundedLipschitz.dBL
  refine congrArg sSup ?_
  ext t
  constructor
  · rintro ⟨φ,h,b,l,e⟩
    exact ⟨φ,⟨h,b,l⟩,e⟩
  rintro ⟨φ,h,e⟩
  exact ⟨φ,h.measurable,h.bounded,h.lipschitz,e⟩

def uniformError (v : Circle) (y : ℝ) (M : ℝ≥0∞) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x : Word n → ℂ, choice v y x →
    0 ≤ distance v y M x - |mass v y n - M.toReal| ∧
    distance v y M x - |mass v y n - M.toReal| < ε

def testResults (v : Circle) (y : ℝ) (M : ℝ≥0∞) :=
  let κ := condDistrib id (project v) tiny.natural y
  let S := fibre v y
  (∀ x : (n : ℕ) → Word n → ℂ, (∀ n, choice v y (x n)) →
    ∀ φ : ℂ → ℝ, Measurable φ → ContinuousOn φ S → (∀ z ∈ S, 0 ≤ φ z) →
      limsup (fun n => empirical v y (x n) φ) atTop = M.toReal * ∫ z, φ z ∂κ) ∧
  (∀ i : ℕ → ℕ, Tendsto i atTop atTop →
    ∀ x : (j : ℕ) → Word (i j) → ℂ, (∀ j, choice v y (x j)) →
      (Tendsto (fun j => mass v y (i j)) atTop (𝓝 M.toReal) →
        ∀ φ : ℂ → ℝ, Measurable φ → ContinuousOn φ S →
          Tendsto (fun j => (∑ w ∈ words v y (i j), φ (x j w)) /
            (words v y (i j)).card) atTop (𝓝 (∫ z, φ z ∂κ))) ∧
      (∀ ν : Measure ℂ, IsFiniteMeasure ν →
        (∀ φ : ℂ → ℝ, Continuous φ → (∀ z, φ z ∈ Icc 0 1) →
          Tendsto (fun j => empirical v y (x j) φ) atTop (𝓝 (∫ z, φ z ∂ν))) →
        ν ≤ M • κ))

theorem representatives (v : Circle) (y : ℝ) (n : ℕ) :
    ∃ x : Word n → ℂ, choice v y x :=
  RepresentativeCells.exists_representatives v y n

theorem common :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≤ 50 ∧ ∀ᵐ θ : ℝ,
      let v := Circle.exp θ
      let N := project v '' tiny.attractor
      let f := (tiny.natural.map (project v)).rnDeriv volume
      ∀ᵐ y ∂volume.restrict N,
        let M := C * f y
        0 < M ∧ M ≠ ∞ ∧
        (∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun j => mass v y (i j)) atTop (𝓝 M.toReal)) ∧
        uniformError v y M ∧ testResults v y M := by
  obtain ⟨C,pos,cap,angles⟩ := BLAsymptotic.typical
  refine ⟨C,pos,cap,?_⟩
  filter_upwards [angles] with θ direction
  filter_upwards [direction.2] with y h
  obtain ⟨law,uniform⟩ := h
  have eq (n : ℕ) : mass (Circle.exp θ) y n = PanelSums.realCount (Circle.exp θ) y univ n :=
    (PanelSums.count_formula (Circle.exp θ) y univ n).symm
  refine ⟨law.positive,law.finite,?_,?_,?_,?_⟩
  · obtain ⟨i,strict,t⟩ := law.attain
    refine ⟨i,strict,?_⟩
    simp only [eq]
    exact (ENNReal.tendsto_toReal law.finite).comp t
  · intro ε p
    filter_upwards [uniform ε p] with n u x hx
    simp only [distance_eq,eq]
    exact u x hx
  · intro x hx φ m c nonneg
    exact WeakRecovery.test_limsup law hx ⟨m,c⟩ nonneg
  intro i hi x hx
  constructor
  · intro t φ m c
    have e (n : ℕ) : ENNReal.ofReal (mass (Circle.exp θ) y n) =
        ConditionalPowers.GPCountBudget.budget (Circle.exp θ) n y := by
      rw [eq,PanelSums.realCount,ENNReal.ofReal_toReal]
      · rfl
      rw [ConditionalPowers.GPCountBudget.real_form]
      exact ENNReal.ofReal_ne_top
    change Tendsto (fun j => mass (Circle.exp θ) y (i j)) atTop
      (𝓝 (C * CommonLaw.density (Circle.exp θ) y).toReal) at t
    have lim := (ENNReal.continuous_ofReal.tendsto _).comp t
    simp only [Function.comp_def,e,ENNReal.ofReal_toReal law.finite] at lim
    exact WeakRecovery.probability_limit law hi lim hx ⟨m,c⟩
  intro ν fin weak
  letI := fin
  exact WeakDomination.dominated law hi hx weak

#print axioms representatives
#print axioms common

end SliceOscillations.RecoveryStatement
