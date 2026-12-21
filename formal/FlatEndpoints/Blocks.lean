import FlatEndpoints.Codes
import FlatEndpoints.Grid

/-! Arbitrarily long truncations, allowing a different radix and a
different alphabet of coarse pairs at every level. -/

noncomputable section

open Filter Topology Finset

namespace FlatEndpoints

structure Block where
  base : ℕ
  positive : 0 < base
  Input : Type
  finite : Fintype Input
  digit : Input → ℕ
  recover : Radix.Faithful base digit

namespace Block

attribute [instance] finite

def count (b : Block) : ℕ := Fintype.card b.Input

/-- Assemble a block from the finite fibre bounds at the coarse scale. -/
def ofCoarse {A : Type} [Fintype A] {R g d : ℕ} (hR : 0 < R) (b : A → ℕ)
    (S : Finset (Fin g)) (T : Finset (Fin d))
    (h : ∀ r : ℕ, Fintype.card {a : A // b a % R = r} ≤ 2 ^ Tᶜ.card) : Block :=
  let v := Classical.choose (Codes.assign b S T h)
  { base := R * 2 ^ g * 2 ^ d
    positive := by positivity
    Input := Codes.Row A S T
    finite := inferInstance
    digit := Codes.corrected b v
    recover := (Classical.choose_spec (Codes.assign b S T h)).1 }

theorem count_ofCoarse {A : Type} [Fintype A] {R g d : ℕ} (hR : 0 < R) (b : A → ℕ)
    (S : Finset (Fin g)) (T : Finset (Fin d))
    (h : ∀ r : ℕ, Fintype.card {a : A // b a % R = r} ≤ 2 ^ Tᶜ.card) :
    (ofCoarse hR b S T h).count * 2 ^ Tᶜ.card = Fintype.card A * 2 ^ g * 2 ^ d :=
  Codes.row_card S T

def empty : Block where
  base := 1
  positive := Nat.zero_lt_one
  Input := Unit
  finite := inferInstance
  digit := fun _ ↦ 0
  recover := fun _ _ _ ↦ Subsingleton.elim _ _

def append (a b : Block) : Block where
  base := a.base * b.base
  positive := Nat.mul_pos a.positive b.positive
  Input := a.Input × b.Input
  finite := inferInstance
  digit := fun z ↦ a.digit z.1 * b.base + b.digit z.2
  recover := Radix.snoc a.recover b.recover b.positive

def truncateAt (b : ℕ → Block) : ℕ → Block
  | 0 => empty
  | n+1 => (truncateAt b n).append (b n)

theorem sizes (b : ℕ → Block) (n : ℕ) :
    (truncateAt b n).base = ∏ i ∈ range n, (b i).base ∧
    (truncateAt b n).count = ∏ i ∈ range n, (b i).count := by
  induction n with
  | zero => simp [truncateAt, empty, count]
  | succ n ih =>
    rw [truncateAt, prod_range_succ, prod_range_succ, ← ih.1, ← ih.2]
    exact ⟨rfl, Fintype.card_prod (truncateAt b n).Input (b n).Input⟩

theorem base_tendsto (b : ℕ → Block) (hb : ∀ i, 2 ≤ (b i).base) :
    Tendsto (fun n ↦ (truncateAt b n).base) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ ↦ n) _ tendsto_id
  intro n
  change n ≤ (truncateAt b n).base
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n + 1 ≤ (truncateAt b n).base * (b n).base
    have h := Nat.mul_le_mul_left (truncateAt b n).base (hb n)
    have := (truncateAt b n).positive
    omega

theorem limit (b : ℕ → Block) (hb : ∀ i, 2 ≤ (b i).base)
    {C L : ℝ} (hc : 0 < C)
    (hmass : ∀ n, (∏ i ∈ range n, ((b i).base : ℝ)) ≤
      C * ∏ i ∈ range n, ((b i).count : ℝ))
    {f : ℝ → ℝ} (hf : Continuous f) (hpos : ∀ x, 0 ≤ f x)
    (hlimit : Tendsto (fun n ↦ Radix.test (truncateAt b n).base (truncateAt b n).digit f)
      atTop (𝓝 L)) :
    L ≤ C * ∫ x in (0 : ℝ)..1, f x := by
  apply Radix.limit_test hc hf hpos (base_tendsto b hb)
    (fun i ↦ (truncateAt b i).digit) (fun i ↦ (truncateAt b i).recover) _ hlimit
  intro n
  change ((truncateAt b n).base : ℝ) ≤ C * (truncateAt b n).count
  rw [(sizes b n).1, (sizes b n).2, Nat.cast_prod, Nat.cast_prod]
  exact hmass n

end Block

end FlatEndpoints
