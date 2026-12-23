import CutOverlaps.HistoryOrientFixed

/-! Concrete short gates. The index set is fixed before n, and
all charges in c are independent of the stopping length n. -/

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

variable (p : Split.Sep d a) (L : Bool → List A) (T : ℕ → Bool → List A)

theorem bridge_bound (d : Disks.Ground F K D I V i r) (J : ℕ) :
    ∃ b : ℕ, ∀ s : Bool × Fin J × Bool, Split.fee d (link L T s) ≤ b := by
  obtain ⟨t,bd⟩ := (Set.finite_range
    (fun s : Bool × Fin J × Bool => Split.fee d (link L T s))).bddAbove
  exact ⟨⌈t⌉₊,fun s => (bd (mem_range_self s)).trans (Nat.le_ceil _)⟩

variable (l M : ℕ)


theorem supply [NeZero J] (ready : Width p δ J) :
    ∃ c : ℕ, ∀ n : ℕ, J + Split.reach d ≤ l*n →
      ∀ {ε η : ℝ}, 0 ≤ ε → Gain φ K I D L T δ η ε M J (l*n) →
        Small d n (6*M*l) (l*n) J δ a η c
          (law (p.restart n (2*l)) M J) (word (p.restart n (2*l)) (link L T) M)
          (idx (p.restart n (2*l)) M J) (seen (p.restart n (2*l)) M J) := by
  obtain ⟨b,size⟩ := bridge_bound L T d J
  let c₀ := extra p (2*l)
  let h := (2*l:ℕ)*(p.extra+Split.tax d)+Split.tax d
  let c₁ := ⌈Split.tax d+(M*(3*h+b+Split.tax d)+Split.tax d)⌉₊
  let c₂ := M*(3*c₀+b+fee d)+fee d
  let c₃ := M*((3*(J+Split.reach d)+2*c₀+b)+(3*c₀+b+fee d))
  refine ⟨max c₁ (max c₂ c₃),?_⟩
  intro n enough ε η nn gain
  let S := p.restart n (2*l)
  have scale : 2*(l*n) = 2*l*n := by ring
  have deep : Depth φ I (l*n) S.word := by
    intro x
    rw [scale,Nat.cast_mul]
    exact (p.restart_cost n (2*l) x).1
  have prof := short_profile p ready nn (show l*n+J+Split.reach d ≤ 2*l*n by omega)
  obtain ⟨thin,rich⟩ := actual S L T gain deep prof
  refine ⟨?_,?_,?_,apart (d := d) S _ M (p.restart_disjoint n (2*l)),thin,rich⟩
  · have u := batch S (link L T) (p.batch ready.rate n (2*l)) size M
    rw [show M*(3*(2*l)) = 6*M*l by ring] at u
    exact u.weaken ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _)))
  · have u := profile S (link L T) ready.positive.le (restarted p ready n (2*l)) size M
    rw [show M*(3*(2*l*n)) = 6*M*l*n by ring] at u
    exact u.weaken ready.positive.le ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  refine le_trans ?_ (price S M J)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (p.restart_info ready.rate n (2*l))
    (show 0 ≤ 3*(M:ℝ) by positivity))
  push_cast
  exact le_of_eq (by ring)

end ShortGate

end CutOverlaps.History.Oriented
