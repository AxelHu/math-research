import CutOverlaps.HistoryOrientCosts

/-! Price each bridge after fixing its public index, then average
back. Pull the derivative observation through the exact reindexing. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped Classical
namespace CutOverlaps.History.Oriented
open Cells Phase Components GroupGain Sets

variable {A : Type*} [Fintype A] {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {D : ℝ} {i : A} {r : ℂ}
  {F : RealMultipliers.OpenFamily Ω φ} {g : Disks.Ground F K D I V i r}
  {L : Bool → List A} {T : ℕ → Bool → List A} {q : Pack A} {J N m : ℕ}

open RealMultipliers (word_append)
local notation "W" => RealMultipliers.word φ
variable {z w : ℂ} {x y a h ε : ℝ}

variable (d : Disks.Ground F K D I V i r) {C η δ : ℝ}

variable {X Y Z : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {τ : Measure Z} [IsProbabilityMeasure τ] {n k j l b c e u v t M : ℕ}
    {a₀ B : ℝ}

variable {d} {U : X → List A} {U' : Y → List A}

namespace ShortGate

variable (s : Split.Draw A) {β α : ℝ}

variable (bridge : Bool × Fin J × Bool → List A)

theorem fixed_profile (pos : 0 ≤ δ) (h : Good d J δ n c j s.ν s.word)
    (size : ∀ x, Split.fee d (bridge x) ≤ b) (l : ℕ) (x : Index l J) :
    Good d J δ (l*(3*n)) (l*(3*c+b+fee d)+fee d)
      (l*((3*j+2*c+b)+(3*c+b+fee d)))
      ((endsLaw s l).prod (middleLaw s l)) (fun z => word s bridge l (x,z)) := by
  induction l with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add]
    exact Good.aux (fun _ => empty_fee)
  | succ l ih =>
    have g := (block s bridge pos h size (x 0)).concat pos (ih (Fin.tail x))
    simp only [Nat.succ_mul l]
    rw [Nat.add_comm (l*(3*n)),Nat.add_comm (l*(3*c+b+fee d)),Nat.add_assoc (3*c+b+fee d),
      Nat.add_comm (l*((3*j+2*c+b)+(3*c+b+fee d)))]
    exact g.reindex (peel s l) (peel_weight s l) (fun _ => rfl)

theorem profile [NeZero J] (pos : 0 ≤ δ) (h : Good d J δ n c j s.ν s.word)
    (size : ∀ x, Split.fee d (bridge x) ≤ b) (l : ℕ) :
    Good d J δ (l*(3*n)) (l*(3*c+b+fee d)+fee d)
      (l*((3*j+2*c+b)+(3*c+b+fee d)))
      (law s l J) (word s bridge l) :=
  Good.mix (fixed_profile s bridge pos h size l)

variable (L : Bool → List A) (T : ℕ → Bool → List A)

omit [Fintype A] in
theorem pulled (z : ℂ) (φ : A → ℂ → ℂ) (D : ℝ) (M J N : ℕ)
    [NeZero J] :
    Lens.polar D N (fun u : Records s M J => deriv
      (RealMultipliers.word φ (word s (link L T) M u)) z) =
    (Lens.polar D N (fun u => deriv
      (RealMultipliers.word φ (composite s.word s.word s.word L T M u)) z)).read
      (grouped_map s M J).measurable := by
  simp_rw [specialize]
  apply Cells.ext
  intro x
  unfold Lens.polar
  split <;> rfl

omit [Fintype A] in
theorem actual [NeZero J] (gain : Gain φ K I D L T δ η ε M J N)
    (deep : Depth φ I N s.word) (prof : Profile φ K s.ν s.word N J δ ε) :
    (∀ u v, v ∈ (seen s M J).atPoint u → ∀ x ∈ I,
      dist (W (word s (link L T) M u) x) (W (word s (link L T) M v) x) ≤ period N) ∧
    ∀ z ∈ K, (D-η)*N ≤ entropy (law s M J) univ
      (Lens.polar D N (fun v => deriv (W (word s (link L T) M v)) z)) (seen s M J) := by
  obtain ⟨thin,rich⟩ := gain s.ν s.ν s.ν s.word s.word s.word deep deep prof
  refine ⟨fun u v known x hx => ?_,fun z hz => ?_⟩
  · rw [specialize,specialize]
    exact thin _ _ known _ hx
  rw [pulled,grouped_entropy]
  exact rich z hz

end ShortGate

end CutOverlaps.History.Oriented
