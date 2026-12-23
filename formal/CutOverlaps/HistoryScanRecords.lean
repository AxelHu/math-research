import CutOverlaps.PlaceSelectMeshGeometry
import CutOverlaps.ClockPacketGeometry

/-! The finite-alphabet identities from the interval case only
use the alphabet and its law. Supply those fields through a
constant auxiliary family; no spatial statements use this model.
The actual maps, locations and reports below all use the complex
word distinguished by the record. -/

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Scan
open Cells Dictionary Angles TestGeometry DistinctPressure.PacketGain Phase Components
variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}
    {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    {X Y Z : Type}

variable (q : Pack A)

def records : Source ∅ where
  A := q.R
  ν := q.ν
  f := fun _ x => x/2
  sys := by
    refine ⟨?_,?_,?_⟩
    · intro j x hx
      exact ⟨div_nonneg hx.1 (by norm_num),by linarith [hx.2]⟩
    · intro j x _
      exact analyticAt_id.div_const
    intro j x _
    rw [((hasDerivAt_id' x).div_const (2:ℝ)).deriv]
    norm_num
  forward := by simp [ambient]
  slots := 1
  pos := one_pos

abbrev law (l : ℕ) := Clock.row (records q) l
abbrev listing (L : q.R → X) (l : ℕ) := Clock.listing (records q) L l

def Forward (φ : A → ℂ → ℂ) (I : Set ℂ) (P : q.R → ℕ) (v : ℕ) : Prop :=
  ∀ a b, P a = P b → ∀ z ∈ I, dist (q.map φ a z) (q.map φ b z) ≤ period v

def Report (φ : A → ℂ → ℂ) (I : Set ℂ) (R : Word q.R l → X) (v : ℕ) : Prop :=
  ∀ a b, R a = R b → ∀ z ∈ I,
    dist (RealMultipliers.word φ (q.row a) z) (RealMultipliers.word φ (q.row b) z) ≤ period v

def LowCost (φ : A → ℂ → ℂ) (I : Set ℂ) (L : q.R → X) (v : ℕ) (b : ℝ) : Prop :=
  ∃ P : q.R → ℕ, Forward q φ I P v ∧ entropy q.paths univ (symbol P) (symbol L) ≤ b

abbrev FromRight (L : q.R → X) (R : Word q.R l → Y) (b : ℝ) :=
  Clock.FromRight (records q) L R b

variable [Fintype A] (p : Normal F K D I V i r)

def FromLeft (L : q.R → X) (v : ℕ) :=
  entropy q.paths univ (symbol L) (q.location p v)

def pointPrice (v : ℕ) :=
  entropy q.paths univ (q.location p v) (blank _)


end CutOverlaps.History.Sets.Scan
