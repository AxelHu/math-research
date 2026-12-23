import CutOverlaps.HistorySetsCurve
import CutOverlaps.HistorySetsPlane
import CutOverlaps.HistorySetsDomain
import CutOverlaps.HistorySetsGain

/-! The two scalar geometric cases, and the precise output needed
from a free subsystem. Injectivity is required only within each
length. A nonreal multiplier may belong to a product of the blocks. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

variable {L d k : ℕ} {u v z : Function.End Ω}
variable {E : Finset (Function.End Ω)} {D : ℝ}

def Shape (Ω : Set ℂ) (f : A → ℂ → ℂ) (D : ℝ) :=
  (D = 1 ∧ InvariantCurve Ω (range f)) ∨ (D = 2 ∧ ¬ AllReal Ω f)

def Free (Ω : Set ℂ) (f : A → ℂ → ℂ) : Prop :=
  ∀ n, ∀ w v : Path A,
    EqOn (Components.composeMaps f n w) (Components.composeMaps f n v) Ω →
      block 0 n w = block 0 n v

structure Chosen (E : Finset (Function.End Ω)) (D : ℝ) : Prop where
  live : E.Nonempty
  free : ∀ n : ℕ, Function.Injective (fun w : Word (↥E) n =>
    (List.ofFn fun i => (w i).val).prod)
  moves : ∀ x ∈ Ω, ∃ a ∈ E, act a x ≠ x
  nonreal : D = 2 → ¬ AllReal Ω (family E)

def Retains (F : OpenFamily Ω f) (K : Set ℂ) (D s : ℝ) :=
  ∃ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∃ E ⊆ level F n, Chosen E D ∧
      C * Z K F s n ≤ ((n:ℝ)+1)^k * part E (scale K) s

omit [Fintype A] [Nonempty A] in
theorem Shape.positive (shape : Shape Ω f D) : 0 < D := by
  rcases shape with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> norm_num

theorem Core.cap (c : Core F K) (shape : Shape Ω f D) : upperBox K ≤ ENNReal.ofReal D := by
  rcases shape with ⟨rfl,curve⟩ | ⟨rfl,_⟩
  · obtain ⟨o,ho⟩ := F.conn.nonempty
    rw [c.unique ho]
    exact Cap.axis F ho curve
  exact Cap.plane c.compact

theorem Core.upper_scalar (c : Core F K) (shape : Shape Ω f D)
    (hs : 0 ≤ s) (zero : pressure K F s = 0) :
    upperBox K ≤ ENNReal.ofReal (min D s) := by
  rw [ENNReal.ofReal_min]
  exact le_min (c.cap shape) (c.upper hs zero)

theorem Chosen.free_family (good : Chosen E D) : Free Ω (family E) := by
  intro n w v eq
  apply good.free
  rw [composed_word,composed_word] at eq
  have same := (family_word (List.ofFn (block 0 n w))).trans
    (eq.trans (family_word (List.ofFn (block 0 n v))).symm)
  simpa only [List.map_ofFn,Function.comp_def] using act_ext.mp same

theorem Chosen.nonreal_letter (a : Function.End Ω) (ha : a ∈ E)
    (hx : x ∈ Ω) (fix : act a x = x) (nr : (deriv (act a) x).im ≠ 0) :
    ¬ AllReal Ω (family E) := by
  intro real
  have eq : RealMultipliers.word (family E) [⟨a,ha⟩] = act a := rfl
  exact nr (by
    rw [←eq]
    exact real [⟨a,ha⟩] (by simp) x hx (by rwa [eq]))

end CutOverlaps.History.Sets
