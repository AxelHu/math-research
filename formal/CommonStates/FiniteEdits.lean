import CommonStates.HalfLines
import CommonStates.Partial
import CommonStates.Refine

/-!
# Forgetting finite pieces at sample-dependent locations

Two streams are related if they agree after possibly unequal finite
prefixes. The lengths need not be bounded, and the edit can be chosen
after seeing the full path.
-/

open MeasureTheory Set Filter

namespace CommonStates.Process

universe u

variable {Λ : Type u} [MeasurableSpace Λ]

def SameTail (x y : ℕ → Λ) : Prop :=
  ∃ a b : ℕ, ∀ n : ℕ, x (a + n) = y (b + n)

abbrev Patch (Λ : Type u) := (Σ n : ℕ, Fin n → Λ) × ℕ

def applyPatch (p : Patch Λ) (y : ℕ → Λ) (i : ℕ) : Λ :=
  if h : i < p.1.1 then p.1.2 ⟨i, h⟩ else y (p.2 + (i - p.1.1))

theorem m_patch (p : Patch Λ) : Measurable (applyPatch p) := by
  apply measurable_pi_lambda
  intro i
  dsimp only [applyPatch]
  split_ifs with h
  · exact measurable_const
  · exact measurable_pi_apply _

omit [MeasurableSpace Λ] in
theorem SameTail.patch {x y : ℕ → Λ} (h : SameTail x y) :
    ∃ p : Patch Λ, x = applyPatch p y := by
  obtain ⟨a, b, he⟩ := h
  refine ⟨(⟨a, fun i => x i⟩, b), ?_⟩
  funext i
  dsimp only [applyPatch]
  split_ifs with hi
  · rfl
  · have hh := he (i - a)
    rw [Nat.add_sub_of_le (le_of_not_gt hi)] at hh
    exact hh

variable [MeasurableSingletonClass Λ] [Countable Λ]
variable {Ω : Type*} [MeasurableSpace Ω]
variable {Z V : Ω → (ℕ → Λ) × (ℕ → Λ)}

theorem stream_equality : MeasurableEq (ℕ → Λ) := by
  constructor
  have h : Set.diagonal (ℕ → Λ) =
      ⋂ n : ℕ, {z : (ℕ → Λ) × (ℕ → Λ) | z.1 n = z.2 n} := by
    ext z
    rw [mem_iInter]
    exact funext_iff
  rw [h]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd)

def edits (hZ : Measurable Z) (hV : Measurable V)
    (he : ∀ x, SameTail (Z x).1 (V x).1 ∧ SameTail (Z x).2 (V x).2) :
    Joint.Branches V Z (Patch Λ × Patch Λ) where
  domain p := {x | Z x = Prod.map (applyPatch p.1) (applyPatch p.2) (V x)}
  measurable p := by
    letI : MeasurableEq (ℕ → Λ) := stream_equality
    letI : MeasurableEq ((ℕ → Λ) × (ℕ → Λ)) := Readout.measurableEq_pair
    exact measurableSet_eq_fun hZ (((m_patch p.1).prodMap (m_patch p.2)).comp hV)
  cover x := by
    obtain ⟨p, hp⟩ := (he x).1.patch
    obtain ⟨q, hq⟩ := (he x).2.patch
    exact ⟨(p, q), Prod.ext hp hq⟩
  left p := applyPatch p.1
  right p := applyPatch p.2
  mLeft p := m_patch _
  mRight p := m_patch _
  apply _ _ h := h

variable {μ : Measure (ℤ → Λ)} [IsProbabilityMeasure μ]

theorem after_edits (h : Ergodic shift μ)
    {W : (ℤ → Λ) → (ℕ → Λ) × (ℕ → Λ)} (hW : Measurable W)
    (he : ∀ x, SameTail (cut 0 x).1 (W x).1 ∧ SameTail (cut 0 x).2 (W x).2)
    {ν : Measure (ℤ → Λ)} [IsFiniteMeasure ν] (hν : ν ≪ μ)
    {α β : Measure (ℕ → Λ)} [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hn : ¬ ν.map W ⟂ₘ α.prod β) :
    μ.map (cut 0) ≪ (μ.map (cut 0)).fst.prod (μ.map (cut 0)).snd :=
  Joint.from_partial h (m_cut 0) hW (move 0) (edits (m_cut 0) hW he) hν hn

end CommonStates.Process
