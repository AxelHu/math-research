import DependentRotations.WeakCosets
import DependentRotations.WeakUniform

/-!
# From products in the ambient group to the operator hypotheses

An actual product approximation in the kernel implies the operator net.
No information concerning the test vector enters the definition of a net.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory Filter

variable {G K I α U : Type*} [Group G] [Group K] [Group I]
  [MeasurableSpace G] [MeasurableMul G] {μ : Measure G} [μ.IsMulLeftInvariant]
  {d : G → G → ℝ}

def wordValue (a : α → K) (w : List α) := (w.map a).prod

def ratioProd (p : U → K) (l : List (U × U)) :=
  (l.map fun u => (p u.1)⁻¹ * p u.2).prod

omit [Group G] [Group I] [MeasurableMul G] [μ.IsMulLeftInvariant] in
theorem FiberFlow.ratio_action (φ : FiberFlow K I μ) (p : U → K)
    (l : List (U × U)) (x : FiberSpace I μ) :
    act (φ.op ∘ p) l x = φ.op (ratioProd p l) x := by
  induction l with
  | nil =>
    change x = φ.pull 1 x
    rw [φ.pull_one]
  | cons u l ih =>
    change φ.pull (p u.1)⁻¹ (φ.pull (p u.2) (act (φ.op ∘ p) l x)) =
      φ.pull ((p u.1)⁻¹ * p u.2 * ratioProd p l) x
    rw [ih, φ.pull_mul, φ.pull_mul]
    rfl

namespace CosetData
variable (c : CosetData K I μ d)

def right (g : G) := c.flow.op (c.incl g)

def words (a : α → K) (w : List α) := c.flow.op (wordValue a w)

theorem outside (a : α → K) : OutsideFirst (c.words a) := by
  intro v w
  simp only [words, wordValue, List.map_append, List.prod_append, c.flow.op_mul]

theorem normalizes (a : α → K) (w : List α) :
    Normalizes μ c.right d (c.words a w).symm := by
  let k := wordValue a w
  refine ⟨c.twist k,c.twist_mp k,c.twist_dist k,?_⟩
  intro g x
  change c.flow.pull (c.incl g) (c.flow.pull k⁻¹ x) =
    c.flow.pull k⁻¹ (c.flow.pull (c.incl (c.twist k g)) x)
  rw [← c.flow.pull_mul, ← c.flow.pull_mul, c.twist_eq]
  congr 1
  group

/-- Group-level input. It suffices that the whole product has zero
label. The application uses ratios which already have zero labels. -/
def GroupNets (a : α → K) (b : ℕ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ e C : ℝ, ∀ᶠ m : ℕ in atTop, ∃ M : ℕ,
    (M:ℝ) ≤ C * Real.log m ^ e ∧ ∀ g : G, ∃ h : G,
      ∃ l : List ((Fin b → α) × (Fin b → α)),
      d h g ≤ (m:ℝ)^(-B) ∧ l.length ≤ M ∧
        ratioProd (fun w => wordValue a (List.ofFn w)) l = c.incl h

theorem nets {a : α → K} {b : ℕ} (hn : c.GroupNets a b) :
    PolylogNets (c.words a) c.right d b := by
  intro B hB
  obtain ⟨e, C, h⟩ := hn B hB
  refine ⟨e,C,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨M,hM,hnet⟩ := hm
  refine ⟨M, hM, ?_⟩
  rw [blockOp, Nat.mul_one]
  intro g
  obtain ⟨h,l,hd,hl,he⟩ := hnet g
  refine ⟨h,l,hd,hl,?_⟩
  intro x
  have hx := c.flow.ratio_action (fun w : Fin b → α => wordValue a (List.ofFn w)) l x
  rw [he] at hx
  exact hx

end CosetData
end DependentRotations.Mixing
